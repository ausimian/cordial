defmodule Cordial.Machine.AFCTest do
  use ExUnit.Case, async: true

  alias Cordial.Error
  alias Cordial.Machine.AFC
  alias Cordial.Wire.AFCFrame

  describe "request encoding and happy-path replies" do
    test "read_dir encodes OP_READ_DIR and strips '.' and '..'" do
      {m1, [{:send, frame}]} = AFC.step(AFC.new(), {:request, 1, {:read_dir, "/"}})

      assert frame == %AFCFrame{
               operation: AFCFrame.op_read_dir(),
               packet_num: 1,
               header_payload: "/\0",
               data_payload: <<>>
             }

      reply = %AFCFrame{
        operation: AFCFrame.op_data(),
        packet_num: 1,
        header_payload: <<>>,
        data_payload: ".\0..\0DCIM\0Downloads\0"
      }

      assert {m2, [{:reply, {:ok, ["DCIM", "Downloads"]}}]} = AFC.step(m1, {:frame, reply})
      assert m2 == AFC.new()
    end

    test "file_info encodes OP_GET_FILE_INFO and decodes KV pairs" do
      {m1, [{:send, frame}]} = AFC.step(AFC.new(), {:request, 2, {:file_info, "/DCIM"}})

      assert frame == %AFCFrame{
               operation: AFCFrame.op_get_file_info(),
               packet_num: 2,
               header_payload: "/DCIM\0",
               data_payload: <<>>
             }

      reply = %AFCFrame{
        operation: AFCFrame.op_data(),
        packet_num: 2,
        header_payload: <<>>,
        data_payload: "st_ifmt\0S_IFDIR\0st_size\064\0"
      }

      assert {m2, [{:reply, {:ok, %{"st_ifmt" => "S_IFDIR", "st_size" => "64"}}}]} =
               AFC.step(m1, {:frame, reply})

      assert m2 == AFC.new()
    end

    test "file_open_ro encodes OP_FILE_OPEN (RDONLY=1) and parses 64-bit handle" do
      {m1, [{:send, frame}]} = AFC.step(AFC.new(), {:request, 3, {:file_open_ro, "/a.txt"}})

      assert frame == %AFCFrame{
               operation: AFCFrame.op_file_open(),
               packet_num: 3,
               header_payload: <<1::unsigned-little-64, "/a.txt", 0>>,
               data_payload: <<>>
             }

      reply = %AFCFrame{
        operation: AFCFrame.op_file_open_res(),
        packet_num: 3,
        header_payload: <<42::unsigned-little-64>>,
        data_payload: <<>>
      }

      assert {m2, [{:reply, {:ok, 42}}]} = AFC.step(m1, {:frame, reply})
      assert m2 == AFC.new()
    end

    test "file_read returns {:ok, data} on non-empty OP_DATA and :eof on empty OP_DATA or OP_STATUS(0)" do
      {m1, [{:send, frame}]} = AFC.step(AFC.new(), {:request, 4, {:file_read, 42, 128}})

      assert frame == %AFCFrame{
               operation: AFCFrame.op_file_read(),
               packet_num: 4,
               header_payload: <<42::unsigned-little-64, 128::unsigned-little-64>>,
               data_payload: <<>>
             }

      data_reply = %AFCFrame{
        operation: AFCFrame.op_data(),
        packet_num: 4,
        header_payload: <<>>,
        data_payload: "hello"
      }

      assert {m2, [{:reply, {:ok, "hello"}}]} = AFC.step(m1, {:frame, data_reply})
      assert m2 == AFC.new()

      {m3, _} = AFC.step(m2, {:request, 5, {:file_read, 42, 128}})

      empty_eof = %AFCFrame{
        operation: AFCFrame.op_data(),
        packet_num: 5,
        header_payload: <<>>,
        data_payload: <<>>
      }

      assert {m4, [{:reply, :eof}]} = AFC.step(m3, {:frame, empty_eof})
      assert m4 == AFC.new()

      {m5, _} = AFC.step(m4, {:request, 6, {:file_read, 42, 128}})

      status_eof = %AFCFrame{
        operation: AFCFrame.op_status(),
        packet_num: 6,
        header_payload: <<0::unsigned-little-64>>,
        data_payload: <<>>
      }

      assert {m6, [{:reply, :eof}]} = AFC.step(m5, {:frame, status_eof})
      assert m6 == AFC.new()
    end

    test "file_close encodes OP_FILE_CLOSE and accepts OP_STATUS(0)" do
      {m1, [{:send, frame}]} = AFC.step(AFC.new(), {:request, 7, {:file_close, 42}})

      assert frame == %AFCFrame{
               operation: AFCFrame.op_file_close(),
               packet_num: 7,
               header_payload: <<42::unsigned-little-64>>,
               data_payload: <<>>
             }

      ok_status = %AFCFrame{
        operation: AFCFrame.op_status(),
        packet_num: 7,
        header_payload: <<0::unsigned-little-64>>,
        data_payload: <<>>
      }

      assert {m2, [{:reply, :ok}]} = AFC.step(m1, {:frame, ok_status})
      assert m2 == AFC.new()
    end
  end

  describe "error handling and close semantics" do
    test "non-zero OP_STATUS returns recoverable :afc_error and stays :open" do
      {m1, _} = AFC.step(AFC.new(), {:request, 10, {:file_info, "/missing"}})

      err_reply = %AFCFrame{
        operation: AFCFrame.op_status(),
        packet_num: 10,
        header_payload: <<8::unsigned-little-64>>,
        data_payload: <<>>
      }

      assert {m2, [{:reply, {:error, %Error{reason: :afc_error, detail: :object_not_found}}}]} =
               AFC.step(m1, {:frame, err_reply})

      assert m2 == AFC.new()
    end

    test "packet_num mismatch fails and emits :close" do
      {m1, _} = AFC.step(AFC.new(), {:request, 10, {:read_dir, "/"}})

      bad = %AFCFrame{
        operation: AFCFrame.op_data(),
        packet_num: 11,
        header_payload: <<>>,
        data_payload: <<>>
      }

      assert {%AFC{phase: :closed, pending: nil},
              [
                {:reply,
                 {:error, %Error{reason: :invalid_frame, detail: {:packet_num_mismatch, 10, 11}}}},
                :close
              ]} = AFC.step(m1, {:frame, bad})
    end

    test "strict OP_DATA rejects non-empty header_payload and closes" do
      {m1, _} = AFC.step(AFC.new(), {:request, 1, {:file_read, 1, 16}})

      bad = %AFCFrame{
        operation: AFCFrame.op_data(),
        packet_num: 1,
        header_payload: "extra",
        data_payload: "data"
      }

      assert {%AFC{phase: :closed},
              [
                {:reply,
                 {:error, %Error{reason: :invalid_frame, detail: :unexpected_header_payload}}},
                :close
              ]} =
               AFC.step(m1, {:frame, bad})
    end

    test "OP_FILE_READ rejects OP_DATA payloads larger than requested size and closes" do
      {m1, _} = AFC.step(AFC.new(), {:request, 1, {:file_read, 42, 4}})

      oversized = %AFCFrame{
        operation: AFCFrame.op_data(),
        packet_num: 1,
        header_payload: <<>>,
        data_payload: "12345"
      }

      assert {%AFC{phase: :closed, pending: nil},
              [
                {:reply, {:error, %Error{reason: :invalid_frame, detail: :read_reply_too_large}}},
                :close
              ]} = AFC.step(m1, {:frame, oversized})
    end

    test "rejects malformed OP_STATUS, OP_FILE_OPEN_RES, unexpected opcodes, and bad NUL/KV payloads with :close" do
      # Bad OP_STATUS length
      {m1, _} = AFC.step(AFC.new(), {:request, 1, {:file_close, 1}})

      bad_status = %AFCFrame{
        operation: AFCFrame.op_status(),
        packet_num: 1,
        header_payload: <<0::32>>
      }

      assert {%AFC{phase: :closed},
              [
                {:reply,
                 {:error, %Error{reason: :invalid_frame, detail: :invalid_status_payload}}},
                :close
              ]} =
               AFC.step(m1, {:frame, bad_status})

      # OP_STATUS(0) on read_dir is unexpected
      {m2, _} = AFC.step(AFC.new(), {:request, 1, {:read_dir, "/"}})

      ok_status = %AFCFrame{
        operation: AFCFrame.op_status(),
        packet_num: 1,
        header_payload: <<0::64>>
      }

      assert {%AFC{phase: :closed},
              [
                {:reply,
                 {:error, %Error{reason: :invalid_frame, detail: {:unexpected_afc_operation, 1}}}},
                :close
              ]} =
               AFC.step(m2, {:frame, ok_status})

      # Bad OP_FILE_OPEN_RES (non-empty data_payload)
      {m3, _} = AFC.step(AFC.new(), {:request, 1, {:file_open_ro, "/a"}})

      bad_open = %AFCFrame{
        operation: AFCFrame.op_file_open_res(),
        packet_num: 1,
        header_payload: <<1::unsigned-little-64>>,
        data_payload: "extra"
      }

      assert {%AFC{phase: :closed},
              [
                {:reply,
                 {:error, %Error{reason: :invalid_frame, detail: :invalid_file_open_response}}},
                :close
              ]} =
               AFC.step(m3, {:frame, bad_open})

      # Unterminated string in read_dir
      {m4, _} = AFC.step(AFC.new(), {:request, 1, {:read_dir, "/"}})

      bad_dir = %AFCFrame{
        operation: AFCFrame.op_data(),
        packet_num: 1,
        data_payload: "unterminated"
      }

      assert {%AFC{phase: :closed},
              [
                {:reply, {:error, %Error{reason: :invalid_frame, detail: :unterminated_string}}},
                :close
              ]} =
               AFC.step(m4, {:frame, bad_dir})

      # Odd KV pair in file_info
      {m5, _} = AFC.step(AFC.new(), {:request, 1, {:file_info, "/a"}})
      bad_kv = %AFCFrame{operation: AFCFrame.op_data(), packet_num: 1, data_payload: "only_key\0"}

      assert {%AFC{phase: :closed},
              [
                {:reply, {:error, %Error{reason: :invalid_frame, detail: :invalid_file_info}}},
                :close
              ]} =
               AFC.step(m5, {:frame, bad_kv})

      # Unexpected opcode (OP_DATA for file_close)
      {m6, _} = AFC.step(AFC.new(), {:request, 1, {:file_close, 1}})
      bad_op = %AFCFrame{operation: AFCFrame.op_data(), packet_num: 1, data_payload: <<>>}

      assert {%AFC{phase: :closed},
              [
                {:reply,
                 {:error, %Error{reason: :invalid_frame, detail: {:unexpected_afc_operation, 2}}}},
                :close
              ]} =
               AFC.step(m6, {:frame, bad_op})
    end

    test "busy, timeout, closed, transport errors, and unsolicited frames follow single-exchange contract" do
      idle = AFC.new()
      assert {^idle, []} = AFC.step(idle, :timeout)

      {pending, _} = AFC.step(idle, {:request, 1, {:read_dir, "/"}})

      # Second concurrent request rejected as :busy without :send
      assert {^pending, [{:reply, {:error, %Error{reason: :invalid_state, detail: :busy}}}]} =
               AFC.step(pending, {:request, 2, {:file_info, "/"}})

      # Timeout in flight closes
      assert {%AFC{phase: :closed} = closed,
              [{:reply, {:error, %Error{reason: :timeout}}}, :close]} =
               AFC.step(pending, :timeout)

      # Closed rejects further requests without :send
      assert {^closed, [{:reply, {:error, %Error{reason: :closed}}}]} =
               AFC.step(closed, {:request, 2, {:read_dir, "/"}})

      assert {^closed, []} = AFC.step(closed, :timeout)
      assert {^closed, []} = AFC.step(closed, :closed)
      assert {^closed, []} = AFC.step(closed, {:error, :econnreset})

      # Transport error while pending closes
      assert {%AFC{phase: :closed},
              [{:reply, {:error, %Error{reason: :transport_error, detail: :econnreset}}}, :close]} =
               AFC.step(pending, {:error, :econnreset})

      # Unsolicited frame while idle closes
      assert {%AFC{phase: :closed}, [:close]} =
               AFC.step(idle, {:frame, %AFCFrame{operation: AFCFrame.op_data(), packet_num: 1}})
    end
  end
end
