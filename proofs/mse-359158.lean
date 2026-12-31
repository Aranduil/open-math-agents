import OMAStatements.S_mse_359158
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group

section
open OMA.S_mse_359158
variable {A : Type} [AddCommGroup A]

theorem orient_zero (g : Nat) (α : Nat → A) : orientCoboundary g α = 0 := by
  unfold orientCoboundary
  induction g <;> simp_all [addSum]

theorem addSum_double (α : Nat → A) (n : Nat) :
    addSum (fun i => α i + α i) n = addSum α n + addSum α n := by
  induction n <;> simp [addSum, add_add_add_comm, *]

theorem addSum_single (x : A) (n : Nat) (hn : 1 ≤ n) :
    addSum (fun i => if i = 0 then x else 0) n = x := by
  induction n, hn using Nat.le_induction <;> simp_all [addSum, Nat.one_le_iff_ne_zero]

theorem nonOrient_iff (c : Nat) (hc : 1 ≤ c) (c1 c2 : A) :
    NonOrientBundleEq A c c1 c2 ↔ Even (c1 - c2) :=
  ⟨fun ⟨α, h⟩ => ⟨_, h.trans (addSum_double α c)⟩, fun ⟨x, h⟩ => ⟨fun i => if i = 0 then x else 0, by
    rw [h, nonOrientCoboundary, addSum_double, addSum_single x c hc]⟩⟩

theorem OMA.solution : type_of% @OMA.S_mse_359158.main := by
  refine ⟨fun A _ g => ?_, fun A _ c hc => ?_, fun c hc => ?_, fun A _ g k hk c1 c2 => ?_, fun Q _ g => ?_⟩
  · have h (c1 c2 : A) : OrientBundleEq A g c1 c2 ↔ c1 = c2 := by
      simp [OrientBundleEq, orient_zero, sub_eq_zero]
    exact ⟨h, fun hA c => (h _ _).2 (hA c)⟩
  · simp only [nonOrient_iff c hc]
    exact ⟨fun _ _ => .rfl, fun _ => by simp, fun x y h => neg_sub x y ▸ h.neg,
      fun x y z h k => sub_add_sub_cancel x y z ▸ h.add k, fun h c0 => (sub_zero c0).symm ▸ h c0⟩
  · simp [nonOrient_iff c hc, Int.even_or_odd]
  · refine ⟨fun i => if i = 2 * g then c1 - c2 else 0, ?_⟩
    simp [puncCoboundary, orient_zero, addSum_single _ k hk]
  · refine ⟨fun a b => ⟨1, by simp⟩, fun a b a' b' ⟨q, h⟩ => ⟨q⁻¹, fun i hi => by simp [h i hi, mul_assoc]⟩,
      fun a b a' b' a'' b'' ⟨q, h⟩ ⟨p, k⟩ => ⟨p * q, fun i hi => by simp [h i hi, k i hi, mul_assoc]⟩,
      fun a b a' b' h ⟨q, hq⟩ => ?_, fun hg a b a' b' => ⟨by subst hg; rfl, 1, fun i hi => by omega⟩, fun hc => ?_⟩
    · have : ∀ n ≤ g, surfaceCommProd a' b' n = q * surfaceCommProd a b n * q⁻¹ := fun n hn => by
        induction n with
        | zero => simp [surfaceCommProd]
        | succ n ih =>
          simp only [surfaceCommProd, ih (by omega), hq n (by omega)]
          group
      simp_all [IsSurfaceRep]
    · have k (q x : Q) : q * x * q⁻¹ = x := by rw [hc q x, mul_inv_cancel_right]
      refine ⟨fun a b => ?_, fun a b a' b' => by simp [SurfaceRepConj, k]⟩
      unfold IsSurfaceRep
      induction g <;> simp [surfaceCommProd, *]
end
