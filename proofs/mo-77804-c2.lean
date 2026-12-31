import OMAStatements.S_mo_77804_c2

namespace OMA.P_mo_77804_c2
open OMA.S_mo_77804_c2 Finset

lemma two_card {N : ℕ} (E : Finset (Fin N × Fin N)) : ∑ v, degree E v = 2 * #E := by
  simp [degree, sum_add_distrib, sum_card_fiberwise_eq_card_filter, two_mul]

lemma deg_eq {N : ℕ} (E : Finset (Fin N × Fin N)) (h : IsAcyclic E) (v : Fin N) :
    degree E v = #{w | (v, w) ∈ E ∨ (w, v) ∈ E} := by
  have h1 : {e ∈ E | e.1 = v} = image (Prod.mk v) {w | (v, w) ∈ E} := by aesop
  have h2 : {e ∈ E | e.2 = v} = image (·, v) {w | (w, v) ∈ E} := by aesop
  rw [degree, h1, h2, card_image_of_injective _ (Prod.mk_right_injective v),
    card_image_of_injective _ (Prod.mk_left_injective v), ← card_union_of_disjoint, ← filter_or]
  exact disjoint_filter.2 fun w _ h1 h2 => h v (.tail (.single h1) h2)

def G (N r e : ℕ) : Finset (Fin N × Fin N) :=
  {p | p.1 < p.2 ∧ (p.2.1 - p.1.1 ≤ r ∨ N - r ≤ p.2.1 - p.1.1 ∨
    e = 1 ∧ p.2.1 - p.1.1 = N / 2 ∧ p.1.1 < N / 2)}

lemma G_acyclic (N r e : ℕ) : IsAcyclic (G N r e) := fun v h =>
  lt_irrefl v (Relation.transGen_minimal (r' := (· < ·))
    (fun _ _ h => (mem_filter.1 h).2.1) v v h)

lemma G_deg (N r e : ℕ) (he : e ≤ 1) (v : Fin N) (h : r + r + e ≤ N - 1) :
    degree (G N r e) v = r + r + if v.1 < N / 2 * 2 then e else 0 := by
  have := v.neZero
  have := v.2
  generalize hk : (if v.1 < N / 2 * 2 then e else 0) = k
  let x := if v.1 < N / 2 then N / 2 else N - N / 2
  have hT : ∀ t ∈ Icc 1 r ∪ Ico (N - r) N ∪ Ico x (x + k), t < N := fun t ht => by
    simp [x] at ht
    split_ifs at ht hk <;> omega
  rw [deg_eq _ (G_acyclic _ _ _), card_equiv (Equiv.subRight v) (t := attachFin _ hT),
    card_attachFin, card_union_of_disjoint, card_union_of_disjoint]
  · simp; omega
  iterate 2
    exact disjoint_left.2 fun a h1 h2 => by
      simp [x] at h1 h2
      split_ifs at h2 hk <;> omega
  · intro w
    have := Fin.intCast_val_sub_eq_sub_add_ite w v
    simp [G, x]
    split_ifs at this hk ⊢ <;> omega

end OMA.P_mo_77804_c2

open OMA.S_mo_77804_c2 OMA.P_mo_77804_c2 Finset in
theorem OMA.solution : type_of% @OMA.S_mo_77804_c2.main := by
  intro N k hk
  rw [← (show Monotone (· / 2) from fun _ _ => Nat.div_le_div_right).map_min, Nat.mul_min_mul_left]
  constructor
  · generalize hd : min (N - 1) (k - 1) = d
    obtain ⟨r, e, he, rfl⟩ : ∃ r e, e ≤ 1 ∧ d = r + r + e := ⟨d / 2, d % 2, by omega, by omega⟩
    have key (v : Fin N) := G_deg N r e he v (by omega)
    refine ⟨G N r e, G_acyclic N r e, fun v => by rw [key]; split_ifs <;> omega, ?_⟩
    have := two_card (G N r e)
    simp [key, sum_add_distrib, sum_ite, Fin.card_filter_val_lt] at this
    rw [mul_add]
    interval_cases e <;> omega
  · rintro m ⟨E, h1, h2, rfl⟩
    have := sum_le_card_nsmul univ (degree E) (min (N - 1) (k - 1)) fun v _ => le_min (by
      rw [deg_eq E h1]
      refine Nat.le_sub_one_of_lt ((card_lt_univ_of_notMem (x := v) ?_).trans_eq (Fintype.card_fin N))
      simpa using fun h => h1 v (.single h)) (by have := h2 v; omega)
    simp [two_card] at this
    omega
