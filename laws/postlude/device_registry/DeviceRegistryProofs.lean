module

public import Lynx
public import Elixir.Map
public import Elixir.Cordial.Machine.DeviceRegistry
public import Elixir.Cordial.MachineLawsTest

@[expose] public section

namespace DeviceRegistryProofs

theorem attach_then_get (id udid : Lynx.Term)
    (requires :
      Elixir.Cordial.MachineLawsTest.«attach_then_get:requires/2» id udid = .ok Lynx.Term.true) :
    Elixir.Cordial.MachineLawsTest.«attach_then_get:ensures/2» id udid = .ok Lynx.Term.true := by
  cases id <;> simp [Elixir.Cordial.MachineLawsTest.«attach_then_get:requires/2»] at requires
  cases udid <;> simp [Erlang.erlang.«is_binary/1»] at requires
  rename_i n bytes trailing valid
  rcases trailing with ⟨t, ht⟩
  cases t with
  | zero =>
    simp [Elixir.Cordial.MachineLawsTest.«attach_then_get:ensures/2»,
      Elixir.Cordial.Machine.DeviceRegistry.«new/0»,
      Elixir.Cordial.Machine.DeviceRegistry.«attach/2»,
      Elixir.Cordial.Machine.DeviceRegistry.«get/2»,
      Erlang.maps.«put/3», Erlang.maps.«find/2», Erlang.maps.«update/3»,
      Lynx.Term.getMapKeys, Lynx.Term.mapPut, Lynx.Term.mapLookup]
  | succ _ => simp at requires

theorem attach_then_detach (id udid : Lynx.Term)
    (requires :
      Elixir.Cordial.MachineLawsTest.«attach_then_detach:requires/2» id udid = .ok Lynx.Term.true) :
    Elixir.Cordial.MachineLawsTest.«attach_then_detach:ensures/2» id udid = .ok Lynx.Term.true := by
  cases id <;> simp [Elixir.Cordial.MachineLawsTest.«attach_then_detach:requires/2»] at requires
  cases udid <;> simp [Erlang.erlang.«is_binary/1»] at requires
  rename_i n bytes trailing valid
  rcases trailing with ⟨t, ht⟩
  cases t with
  | zero =>
    simp [Elixir.Cordial.MachineLawsTest.«attach_then_detach:ensures/2»,
      Elixir.Cordial.Machine.DeviceRegistry.«new/0»,
      Elixir.Cordial.Machine.DeviceRegistry.«attach/2»,
      Elixir.Cordial.Machine.DeviceRegistry.«detach/2»,
      Elixir.Cordial.Machine.DeviceRegistry.«get/2»,
      Elixir.Map.«pop/2», Elixir.Map.«pop/3»,
      Erlang.maps.«put/3», Erlang.maps.«take/2», Erlang.maps.«find/2», Erlang.maps.«update/3»,
      Lynx.Term.getMapKeys, Lynx.Term.mapPut, Lynx.Term.mapLookup]
  | succ _ => simp at requires

end DeviceRegistryProofs
