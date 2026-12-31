defmodule Cordial.AFC.FileInfo do
  @moduledoc """
  Structured file metadata returned by `Cordial.AFC.stat/3`
  (`OP_GET_FILE_INFO`).

  Known AFC fields (`"st_ifmt"`, `"st_size"`, `"st_blocks"`, `"st_nlink"`,
  `"st_mtime"`, `"st_birthtime"`, `"LinkTarget"`) are parsed into typed struct
  fields, while `:raw` preserves the complete string-to-string key/value map
  returned by `afcd`.
  """

  @type file_type ::
          :regular
          | :directory
          | :symlink
          | :block
          | :char
          | :fifo
          | :socket
          | {:unknown, String.t()}
          | nil

  @type t :: %__MODULE__{
          type: file_type(),
          size: non_neg_integer() | nil,
          blocks: non_neg_integer() | nil,
          nlink: non_neg_integer() | nil,
          mtime_ns: non_neg_integer() | nil,
          birthtime_ns: non_neg_integer() | nil,
          link_target: String.t() | nil,
          raw: %{String.t() => String.t()}
        }

  defstruct [
    :type,
    :size,
    :blocks,
    :nlink,
    :mtime_ns,
    :birthtime_ns,
    :link_target,
    raw: %{}
  ]

  @doc """
  Constructs a `%Cordial.AFC.FileInfo{}` from the decoded string key/value map
  returned by `OP_GET_FILE_INFO`.
  """
  @spec from_raw(%{String.t() => String.t()}) :: t()
  def from_raw(raw) when is_map(raw) do
    %__MODULE__{
      type: parse_type(Map.get(raw, "st_ifmt")),
      size: parse_non_neg_int(Map.get(raw, "st_size")),
      blocks: parse_non_neg_int(Map.get(raw, "st_blocks")),
      nlink: parse_non_neg_int(Map.get(raw, "st_nlink")),
      mtime_ns: parse_non_neg_int(Map.get(raw, "st_mtime")),
      birthtime_ns: parse_non_neg_int(Map.get(raw, "st_birthtime")),
      link_target: parse_optional_binary(Map.get(raw, "LinkTarget")),
      raw: raw
    }
  end

  defp parse_type(nil), do: nil
  defp parse_type("S_IFREG"), do: :regular
  defp parse_type("S_IFDIR"), do: :directory
  defp parse_type("S_IFLNK"), do: :symlink
  defp parse_type("S_IFBLK"), do: :block
  defp parse_type("S_IFCHR"), do: :char
  defp parse_type("S_IFIFO"), do: :fifo
  defp parse_type("S_IFSOCK"), do: :socket
  defp parse_type(other) when is_binary(other), do: {:unknown, other}
  defp parse_type(_other), do: nil

  defp parse_non_neg_int(value) when is_binary(value) do
    case Integer.parse(value) do
      {int, ""} when int >= 0 -> int
      _other -> nil
    end
  end

  defp parse_non_neg_int(_other), do: nil

  defp parse_optional_binary(value) when is_binary(value), do: value
  defp parse_optional_binary(_other), do: nil
end
