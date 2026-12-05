import LeanVerify.Invariants
namespace LeanVerify
theorem edwin_hubble_ai_curve_price_nonzero (supply : Nat) :
    edwin_hubble_aiCurvePrice supply > 0 := by
  unfold edwin_hubble_aiCurvePrice edwin_hubble_aiInitialPrice
  omega

theorem edwin_hubble_ai_unauthorized_disburse_rejected (st : ReserveState) (caller amt : Nat)
    (hAuth : caller != st.authority) : edwin_hubble_aiDisburse st caller amt = none := by
  simp [edwin_hubble_aiDisburse, hAuth]

theorem edwin_hubble_ai_over_reserve_disburse_rejected (st : ReserveState) (caller amt : Nat)
    (hOver : amt > st.reserveLamports) : edwin_hubble_aiDisburse st caller amt = none := by
  unfold edwin_hubble_aiDisburse
  have hCmp : decide (amt > st.reserveLamports) = true := decide_eq_true hOver
  rw [hCmp]
  simp
end LeanVerify
