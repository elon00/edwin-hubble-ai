import LeanVerify.Correctness
namespace LeanVerify
def edwin_hubble_aiInitReserve : ReserveState :=
  { initialized := true, authority := 7, totalSupply := 0, reserveLamports := 500 }
example : (edwin_hubble_aiDisburse edwin_hubble_aiInitReserve 7 200).isSome = true := by decide
example : edwin_hubble_aiDisburse edwin_hubble_aiInitReserve 9 200 = none := by decide
example : edwin_hubble_aiDisburse edwin_hubble_aiInitReserve 7 600 = none := by decide
end LeanVerify
