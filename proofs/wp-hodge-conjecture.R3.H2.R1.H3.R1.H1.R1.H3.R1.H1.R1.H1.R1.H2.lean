import OMAReductions.R_wp_hodge_conjecture_R3_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1

-- Credit: @sashaMSU
-- Source: the standard monomial suggestion of @drdedge in the parent reduction.
open Module MvPolynomial Finset
namespace CoordinateBox
noncomputable section

abbrev I (n : ℕ) := Fin (n+1)
abbrev Exp (n : ℕ) := I n →₀ ℕ
abbrev Header (n k D : ℕ) := I n × (I n → Fin (D+1) ⊕ Fin k)
abbrev Code (n k D b : ℕ) := Header n k D × (Fin k → Fin (b+1))

variable {n k D b : ℕ}
def decode (c : Code n k D b) : Exp n :=
  let v := fun i => Sum.elim (fun a : Fin (D+1) => a.val) (fun j => (c.2 j).val) (c.1.2 i)
  Finsupp.equivFunOnFinite.symm (fun i =>
    if i = c.1.1 then b - ∑ j ∈ univ.erase c.1.1, v j else v i)

def large (D : ℕ) (u : Exp n) := univ.filter (fun i => D ≤ u i)

lemma encode (u : Exp n) (degree : u.degree = b) (few : (large D u).card ≤ k+1) :
    ∃ c : Code n k D b, decode c = u := by
  classical
  obtain ⟨i,hi⟩ : ∃ i : I n, ((large D u).erase i).card ≤ k := by
    rcases (large D u).eq_empty_or_nonempty with h|⟨i,hi⟩
    · exact ⟨0,by simp [h]⟩
    exact ⟨i,by rw [card_erase_of_mem hi]; omega⟩
  let S := (large D u).erase i
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ↥S ≤ Fintype.card (Fin k) by rw [Fintype.card_coe,Fintype.card_fin]; exact hi)
  let a := fun j : ↥S => (⟨u j, by have := Finsupp.le_degree j.val u; omega⟩ : Fin (b+1))
  let t := Function.extend f a (fun _ => 0)
  let h : I n → Fin (D+1) ⊕ Fin k := fun j =>
    if hj : j ∈ S then .inr (f ⟨j,hj⟩) else .inl ⟨min D (u j),by omega⟩
  let v := fun j => Sum.elim (fun a : Fin (D+1) => a.val) (fun l => (t l).val) (h j)
  have get (j) (ne : j ≠ i) : v j = u j := by
    unfold v h
    split <;> rename_i hj
    · simp [t,f.injective.extend_apply,a]
    have lt : u j < D := by
      by_contra! ge
      exact hj (mem_erase.mpr ⟨ne,mem_filter.mpr ⟨mem_univ _,ge⟩⟩)
    simp [min_eq_right lt.le]
  refine ⟨((i,h),t),?_⟩
  ext j
  change (if j = i then b - ∑ l ∈ univ.erase i, v l else v j) = u j
  split <;> rename_i e
  · subst j
    rw [sum_congr rfl (fun l hl => get l (mem_erase.mp hl).1)]
    rw [Finsupp.degree_eq_sum,← sum_erase_add _ _ (mem_univ i)] at degree
    exact (congrArg (fun t => t - ∑ l ∈ univ.erase i, u l) degree.symm).trans
      (Nat.add_sub_cancel_left _ _)
  exact get j e

variable (Z : Finset (I n → ℂ))

def col (u : Exp n) : ↥Z → ℂ := fun z => eval z.val (monomial u 1)
def mat (k D b : ℕ) := Submodule.span ℂ (Set.range (fun c : Code n k D b => col Z (decode c)))

lemma expansion (P : MvPolynomial (I n) ℂ) (v : Exp n) :
    (∑ u ∈ P.support, coeff u P • col Z (v+u)) =
      fun z : ↥Z => eval z.val (monomial v 1) * eval z.val P := by
  funext z
  rw [Finset.sum_apply,eval_eq z.val P,mul_sum]
  apply sum_congr rfl
  intro u _
  change coeff u P * eval z.val (monomial (v+u) 1) = _
  rw [← one_mul (1:ℂ),← monomial_mul,map_mul]
  simp only [eval_monomial,Finsupp.prod,one_mul]
  ring

lemma deg {P : MvPolynomial (I n) ℂ} (h : P.IsHomogeneous b)
    {u} (hu : u ∈ P.support) : Finsupp.degree u = b := by
  rw [Finsupp.degree_eq_weight_one]
  exact h (mem_support_iff.mp hu)

lemma reduce (m : MonomialOrder (I n))
    (cuts : ∀ S : Finset (I n), k+2 ≤ S.card →
      ∃ (r : ℕ) (P : MvPolynomial (I n) ℂ), r ≤ D ∧ P ≠ 0 ∧
        P.IsHomogeneous r ∧ (∀ u ∈ P.support, u.support ⊆ S) ∧
        ∀ z ∈ Z, eval z P = 0)
    (u : Exp n) (hu : u.degree = b) : col Z u ∈ mat Z k D b := by
  classical
  have wf : WellFounded (fun x y : Exp n => m.toSyn x < m.toSyn y) :=
    InvImage.wf m.toSyn wellFounded_lt
  induction u using wf.induction with
  | h u ih =>
    by_cases few : (large D u).card ≤ k+1
    · obtain ⟨c,rfl⟩ := encode u hu few
      exact Submodule.subset_span ⟨c,rfl⟩
    obtain ⟨r,P,rd,nz,hp,sub,zero⟩ := cuts (large D u) (by omega)
    let w := m.degree P
    have wh : w ∈ P.support := MonomialOrder.degree_mem_support nz
    have dw := deg hp wh
    have le : w ≤ u := by
      intro i
      by_cases hi : i ∈ w.support
      · exact (Finsupp.le_degree i w).trans (dw.le.trans
          (rd.trans (mem_filter.mp (sub w wh hi)).2))
      simp [Finsupp.notMem_support_iff.mp hi]
    let v := u - w
    have vw : v + w = u := tsub_add_cancel_of_le le
    have eq : (∑ a ∈ P.support, coeff a P • col Z (v+a)) = 0 := by
      rw [expansion]
      funext z
      rw [zero _ z.property,mul_zero]
      rfl
    have rest : (∑ a ∈ P.support.erase w, coeff a P • col Z (v+a)) ∈ mat Z k D b := by
      apply Submodule.sum_mem
      intro a ha
      obtain ⟨ne,mem⟩ := mem_erase.mp ha
      have lt : m.toSyn a < m.toSyn w := lt_of_le_of_ne (MonomialOrder.le_degree mem)
        (fun e => ne (m.toSyn.injective e))
      apply Submodule.smul_mem
      apply ih (v+a)
      · rw [← vw,map_add,map_add]
        exact add_lt_add_right lt _
      rw [← hu,← vw,map_add,map_add,dw,deg hp mem]
    rw [← sum_erase_add _ _ wh,vw] at eq
    apply ((mat Z k D b).smul_mem_iff (mem_support_iff.mp wh)).mp
    rw [eq_neg_of_add_eq_zero_right eq]
    exact (mat Z k D b).neg_mem rest

end
end CoordinateBox

open CoordinateBox OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
  intro n k D
  classical
  refine ⟨Fintype.card (Header n k D),fun Z cuts b => ?_⟩
  apply le_trans (b:=finrank ℂ (mat Z k D b))
  · apply Submodule.finrank_mono
    apply Submodule.span_le.mpr
    rintro f ⟨p,hp,e⟩
    have eq : (∑ u ∈ p.support, coeff u p • col Z (0+u)) = f := by
      rw [expansion]
      funext z
      simp only [eval_monomial,Finsupp.prod_zero_index,mul_one,one_mul,e]
    rw [← eq]
    apply Submodule.sum_mem
    intro u hu
    rw [zero_add]
    exact (mat Z k D b).smul_mem _ (CoordinateBox.reduce Z MonomialOrder.lex cuts u (deg hp hu))
  apply le_trans (finrank_range_le_card (R:=ℂ) (fun c : Code n k D b => col Z (decode c)))
  simp only [Code,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,le_refl]


