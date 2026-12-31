import OMAStatements.S_mo_257866_c2
import Mathlib

namespace OMA.P_mo_257866_c2

private lemma exists_perfect_gen (m k : ℕ) (hmk : m ≤ k) (hpp : IsPrimePow k) :
    ∃ seat : Fin m → Equiv.Perm (Fin m × Fin k),
      ∀ (r s : Fin m) (p q : Fin m × Fin k), r ≠ s →
        (seat r p).2 = (seat r q).2 → (seat s p).2 = (seat s q).2 → p = q := by
  rw [isPrimePow_nat_iff] at hpp
  obtain ⟨p, n, hp, hn, hpn⟩ := hpp
  have : Fact p.Prime := ⟨hp⟩
  let F := GaloisField p n
  let _ : Fintype F := Fintype.ofFinite F
  have hcardF : Fintype.card F = k := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p n hn.ne', hpn]
  let e : Fin k ≃ F := (Fintype.equivFinOfCardEq hcardF).symm
  let ι : Fin m → F := fun i => e ⟨i.val, lt_of_lt_of_le i.isLt hmk⟩
  have hι_inj : Function.Injective ι := by
    intro i1 i2 h
    have hfin : (⟨i1.val, lt_of_lt_of_le i1.isLt hmk⟩ : Fin k) =
        ⟨i2.val, lt_of_lt_of_le i2.isLt hmk⟩ := e.injective h
    exact Fin.ext (congrArg (fun x : Fin k => x.val) hfin)
  let seat : Fin m → Equiv.Perm (Fin m × Fin k) := fun r =>
    { toFun := fun x => (x.1, e.symm (e x.2 + ι r * ι x.1))
      invFun := fun x => (x.1, e.symm (e x.2 - ι r * ι x.1))
      left_inv := fun ⟨i, j⟩ => by simp
      right_inv := fun ⟨i, j⟩ => by simp }
  refine ⟨seat, fun r s ⟨i1, j1⟩ ⟨i2, j2⟩ hrs h1 h2 => ?_⟩
  simp only [seat, Equiv.coe_fn_mk] at h1 h2
  have h1' : e j1 + ι r * ι i1 = e j2 + ι r * ι i2 := e.symm.injective h1
  have h2' : e j1 + ι s * ι i1 = e j2 + ι s * ι i2 := e.symm.injective h2
  have hmul : (ι r - ι s) * (ι i1 - ι i2) = 0 := by linear_combination h1' - h2'
  have hr_ne : ι r - ι s ≠ 0 := sub_ne_zero.mpr (fun h => hrs (hι_inj h))
  have hi_eq : i1 = i2 := hι_inj (sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hr_ne))
  subst hi_eq
  have hj_eq : j1 = j2 := e.injective (by linear_combination h1')
  exact Prod.ext rfl hj_eq

end OMA.P_mo_257866_c2

theorem OMA.solution : type_of% @OMA.S_mo_257866_c2.main :=
  ⟨fun k h6 hpp => OMA.P_mo_257866_c2.exists_perfect_gen 6 k h6 hpp,
   fun m k hmk hpp => OMA.P_mo_257866_c2.exists_perfect_gen m k hmk hpp⟩
