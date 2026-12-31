import OMAReductions.R_Green68_green_68_variants_f_four_polynomial_R1_H2_R3
import Mathlib

/-!
A restricted second moment for an affine cap. Translate the normals within
the chosen hyperplane to cancel all terms off a single line through each point.
-/

namespace CapSliceH

open Finset
variable {p : ℕ} [Fact p.Prime]
private abbrev V (p : ℕ) := Fin 4 → ZMod p
private abbrev W (p : ℕ) := V p × ZMod p
private abbrev Z (p : ℕ) := ZMod p × V p

private def F (z : Z p) (h : W p) := h.2 * z.1 + ∑ i, h.1 i * z.2 i
private def J (a : ZMod p) : ℤ := 1 - if a = 0 then (p : ℤ) else 0
private def I (x : V p) (h : W p) := J (F (1, x) h)
private def U (z : Z p) : Finset (W p) := univ.filter fun h => F z h = 0

private lemma shift (z : Z p) (h v : W p) (a : ZMod p) :
    F z (h + a • v) = F z h + a * F z v := by
  simp only [F, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, sum_add_distrib, mul_add, mul_sum,
    mul_assoc]
  ring

private lemma vanish (z : Z p) (v : W p) (hv : F z v = 1) (w : W p → ℤ)
    (hw : ∀ h : W p, ∀ a : ZMod p, w (h + a • v) = w h) :
    ∑ h, w h * J (F z h) = 0 := by
  have hp : (0 : ℤ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have cot (b : ZMod p) : ∑ a, J (b + a) = 0 := by
    rw [show (∑ a, J (b + a)) = ∑ a : ZMod p, J a from
      Equiv.sum_comp (Equiv.addLeft b) J]
    simp [J, sum_sub_distrib, ZMod.card]
  have aux (a : ZMod p) : (∑ h, w h * J (F z h)) =
      ∑ h, w h * J (F z h + a) := by
    rw [← Equiv.sum_comp (Equiv.addRight (a • v)) (fun h => w h * J (F z h))]
    simp only [Equiv.coe_addRight, hw, shift, hv, mul_one]
  apply (mul_eq_zero.mp (show (p : ℤ) * (∑ h, w h * J (F z h)) = 0 from ?_)).resolve_left hp.ne'
  calc
    _ = ∑ _a : ZMod p, ∑ h, w h * J (F z h) := by simp [ZMod.card]
    _ = ∑ a : ZMod p, ∑ h, w h * J (F z h + a) := sum_congr rfl fun a _ => aux a
    _ = 0 := by rw [sum_comm]; simp_rw [← mul_sum, cot, mul_zero, sum_const_zero]

private def dir (z : Z p) (x : V p) : V p := z.2 - z.1 • x

private lemma pivot (x : V p) (i : Fin 4) (c b : ZMod p) (z : Z p) :
    F z (Pi.single i c, b - c * x i) = b * z.1 + c * dir z x i := by
  have e : (∑ j, (Pi.single i c : V p) j * z.2 j) = c * z.2 i := by
    rw [sum_eq_single i]
    · simp
    · intro j _ hj
      rw [Pi.single_eq_of_ne hj, zero_mul]
    · simp
  change (b - c * x i) * z.1 + (∑ j, (Pi.single i c : V p) j * z.2 j) = _
  rw [e]
  simp only [dir, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

private lemma scaleF (z : Z p) (v : W p) (a : ZMod p) :
    F z (a • v) = a * F z v := by
  simpa [show F z 0 = 0 by simp [F]] using shift z 0 v a

private lemma nz_coord {v : V p} (h : v ≠ 0) : ∃ i, v i ≠ 0 := by
  by_contra! h'
  exact h (funext h')

private lemma cardU (z : Z p) (hz : z ≠ 0) : ((U z).card : ℤ) = (p:ℤ)^4 := by
  obtain ⟨v,hv⟩ : ∃ v, F z v = 1 := by
    by_cases e : z.1 = 0
    · obtain ⟨i,hi⟩ := nz_coord (v := z.2) (fun h => hz (Prod.ext e h))
      refine ⟨(Pi.single i (z.2 i)⁻¹, 0 - (z.2 i)⁻¹ * (0 : V p) i), ?_⟩
      rw [pivot]
      simp [dir, hi]
    · exact ⟨(0, z.1⁻¹), by simp [F, e]⟩
  have h := vanish z v hv (fun _ => 1) (by intros; rfl)
  simp only [one_mul, J, sum_sub_distrib, ← sum_filter] at h
  have cw : Fintype.card (W p) = p^4*p := by
    simp [W,V,ZMod.card]
  simp only [sum_const, card_univ, cw, nsmul_eq_mul, mul_one, Nat.cast_mul,
    Nat.cast_pow] at h
  exact mul_right_cancel₀ (show (p:ℤ) ≠ 0 by exact_mod_cast (Fact.out : p.Prime).ne_zero)
    (sub_eq_zero.mp h).symm

private lemma slice_cancel (z : Z p) (y : V p) (v : W p)
    (hz : F z v = 0) (hy : F (1,y) v ≠ 0) (w : W p → ℤ)
    (hw : ∀ h : W p, ∀ a : ZMod p, w (h + a • v) = w h) :
    ∑ h ∈ U z, w h * I y h = 0 := by
  rw [U, sum_filter]
  simp_rw [← ite_zero_mul, I]
  refine vanish (1,y) ((F (1,y) v)⁻¹ • v) (by rw [scaleF, inv_mul_cancel₀ hy]) _ ?_
  intro h a
  rw [smul_smul, shift, hz, mul_zero, add_zero, hw]

private def axis (x : V p) (i : Fin 4) (b : ZMod p) : W p := (Pi.single i 1, b - 1 * x i)

private lemma eval_axis (x : V p) (i : Fin 4) (b : ZMod p) (z : Z p) :
    F z (axis x i b) = b * z.1 + dir z x i := by
  rw [axis, pivot, one_mul]

private lemma centered (z : Z p) (x : V p) (hx : dir z x ≠ 0) :
    ∑ h ∈ U z, I x h = 0 := by
  obtain ⟨i,hi⟩ := nz_coord hx
  let v : W p := axis x i 1 + (-(z.1 + dir z x i) / dir z x i) • axis x i 0
  have hz : F z v = 0 := by
    simp only [v, shift, eval_axis, one_mul, zero_mul, zero_add, div_mul_cancel₀ _ hi,
      add_neg_cancel]
  have hy : F (1,x) v ≠ 0 := by simp [v, shift, eval_axis, dir]
  simpa using slice_cancel z x v hz hy (fun _ => 1) (by intros; rfl)

private lemma outside (z : Z p) (x y : V p) (hx : dir z x ≠ 0)
    (hout : ¬ ∃ r : ZMod p, y = r • dir z x + x) :
    ∑ h ∈ U z, I x h * I y h = 0 := by
  obtain ⟨i,hi⟩ := nz_coord hx
  obtain ⟨j,hj⟩ : ∃ j, y j ≠ (y i - x i) / dir z x i * dir z x j + x j := by
    by_contra! e
    exact hout ⟨(y i - x i) / dir z x i, funext e⟩
  let v : W p := axis x j 0 + (-(dir z x j) / dir z x i) • axis x i 0
  have hz : F z v = 0 := by
    simp only [v, shift, eval_axis, zero_mul, zero_add, div_mul_cancel₀ _ hi,
      add_neg_cancel]
  have hy : F (1,y) v ≠ 0 := by
    have eq (k : Fin 4) : dir (1,y) x k = y k - x k := by simp [dir]
    simp only [v, shift, eval_axis, zero_mul, zero_add, eq]
    intro e
    apply hj
    linear_combination (norm := ring) e
  apply slice_cancel z y v hz hy (I x)
  intro h a
  have eq : F (1,x) v = 0 := by simp [v, shift, eval_axis, dir]
  rw [I, shift, eq, mul_zero, add_zero, I]


private lemma cross_bound (z : Z p) (hz : z ≠ 0) (x y : V p) (hx : dir z x ≠ 0) :
    ∑ h ∈ U z, I x h * I y h ≤ (p:ℤ)^5 := by
  have hp : (1:ℤ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).pos
  calc
    _ ≤ ∑ h ∈ U z, ((p:ℤ) + (1-p) * I x h) := by
      apply sum_le_sum
      intro h _
      simp only [I,J]
      split_ifs <;> nlinarith
    _ = (p:ℤ)^5 := by
      rw [sum_add_distrib, ← mul_sum, centered z x hx, mul_zero, add_zero, sum_const,
        nsmul_eq_mul, cardU z hz]
      ring

private lemma row_bound (z : Z p) (hz : z ≠ 0) (B : Finset (V p))
    (hc : Green68.MeetsLinesInAtMost 2 B) (x : V p) (hx : dir z x ≠ 0) :
    (∑ y ∈ B, ∑ h ∈ U z, I x h * I y h) ≤ 2 * (p:ℤ)^5 := by
  classical
  let L := B.filter fun y => ∃ r : ZMod p, y = r • dir z x + x
  have hL : L ⊆ B := filter_subset _ _
  have hl : L.card ≤ 2 := by
    by_contra! e
    obtain ⟨s,hs,hs'⟩ := exists_subset_card_eq (show 2 + 1 ≤ L.card by omega)
    apply hc s (hs.trans hL) hs'
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    exact ⟨x,dir z x,fun y hy => (mem_filter.mp (hs hy)).2⟩
  calc
    _ = ∑ y ∈ L, ∑ h ∈ U z, I x h * I y h := by
      symm
      apply sum_subset hL
      intro y hy hn
      exact outside z x y hx fun h => hn (mem_filter.mpr ⟨hy,h⟩)
    _ ≤ ∑ _y ∈ L, (p:ℤ)^5 := sum_le_sum fun y _ => cross_bound z hz x y hx
    _ ≤ 2 * (p:ℤ)^5 := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hl) (by positivity)

private lemma moment (z : Z p) (hz : z ≠ 0) (B : Finset (V p))
    (hc : Green68.MeetsLinesInAtMost 2 B) (hb : ∀ x ∈ B, dir z x ≠ 0) :
    (∑ h ∈ U z, (∑ x ∈ B, I x h)^2) ≤ (B.card:ℤ) * (2 * (p:ℤ)^5) := by
  simp_rw [sq, sum_mul_sum]
  rw [sum_comm, ← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro x hx
  rw [sum_comm]
  exact row_bound z hz B hc x (hb x hx)

private lemma drop_center (z : Z p) (hz : z ≠ 0) (A : Finset (V p)) (h : W p)
    (hu : h ∈ U z) :
    (∑ x ∈ A, I x h) ≤ ∑ x ∈ A with dir z x ≠ 0, I x h := by
  rw [sum_filter]
  apply sum_le_sum
  intro x _
  split
  · exact le_rfl
  next he =>
    have ex : z.2 = z.1 • x := sub_eq_zero.mp (not_not.mp he)
    have hn : z.1 ≠ 0 := by
      intro e
      exact hz (Prod.ext e (by rw [ex,e,zero_smul]; rfl))
    have hf : F (1,x) h = 0 := by
      have eq : F z h = z.1 * F (1,x) h := by
        simp only [F,ex,Pi.smul_apply,smul_eq_mul,mul_one,mul_add,mul_sum]
        simp only [mul_left_comm (h.1 _) z.1, mul_comm h.2 z.1]
      exact (mul_eq_zero.mp (eq.symm.trans (mem_filter.mp hu).2)).resolve_left hn
    have hp : (1:ℤ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).pos
    simp only [I,J,hf, if_true]
    omega

private lemma restricted (z : Z p) (hz : z ≠ 0) (A : Finset (V p))
    (hc : Green68.MeetsLinesInAtMost 2 A) (t : ℤ) (ht : 0 < t) (R : Finset (W p))
    (hr : ∀ h ∈ R, t ≤ ∑ x ∈ A, I x h) :
    (((R.filter fun h => F z h = 0).card:ℤ) * t^2) ≤ (A.card:ℤ) * (2 * (p:ℤ)^5) := by
  let B := A.filter fun x => dir z x ≠ 0
  have hba : B ⊆ A := filter_subset _ _
  let S := R.filter fun h => F z h = 0
  have hsu : S ⊆ U z := by
    intro h hh
    exact mem_filter.mpr ⟨mem_univ h,(mem_filter.mp hh).2⟩
  calc
    _ = ∑ _h ∈ S, t^2 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ h ∈ S, (∑ x ∈ B, I x h)^2 := by
      apply sum_le_sum
      intro h hh
      exact pow_le_pow_left₀ ht.le ((hr h (mem_filter.mp hh).1).trans
        (drop_center z hz A h (hsu hh))) 2
    _ ≤ ∑ h ∈ U z, (∑ x ∈ B, I x h)^2 :=
      sum_le_sum_of_subset_of_nonneg hsu fun _ _ _ => sq_nonneg _
    _ ≤ (B.card:ℤ) * (2 * (p:ℤ)^5) :=
      moment z hz B (fun s hs => hc s (hs.trans hba)) fun _ hx => (mem_filter.mp hx).2
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card hba) (by positivity)


private lemma finish (n m s : ℕ) (t : ℤ)
    (hm : (p:ℤ)^3*(n:ℤ)^2 ≤ 64*(m:ℤ)*t^2)
    (hs : (s:ℤ)*t^2 ≤ (n:ℤ) * (2 * (p:ℤ)^5)) :
    s*n ≤ 1280*p^2*m := by
  by_cases hn : n = 0
  · simp [hn]
  have hp := (Fact.out : p.Prime).pos
  have hn' : 0 < n := Nat.pos_of_ne_zero hn
  have cut : (s:ℤ)*n ≤ 128*(p:ℤ)^2*m := by
    apply le_of_mul_le_mul_left _ (show 0 < (p:ℤ)^3 * n by positivity)
    calc
      _ = s * ((p:ℤ)^3 * n^2) := by ring
      _ ≤ s * (64*(m:ℤ)*t^2) := mul_le_mul_of_nonneg_left hm (by positivity)
      _ = 64 * (m:ℤ) * (s*t^2) := by ring
      _ ≤ 64 * (m:ℤ) * (n * (2*(p:ℤ)^5)) :=
        mul_le_mul_of_nonneg_left hs (by positivity)
      _ = _ := by ring
  have small : s*n ≤ 128*p^2*m := by exact_mod_cast cut
  exact small.trans (by gcongr; norm_num)

end CapSliceH

open CapSliceH Finset

theorem OMA.solution : OMA.R_Green68_green_68_variants_f_four_polynomial_R1_H2_R3.H1 := by
  intro p hp A hc t ht K D R hm _ z hz
  apply finish (p := p) A.card (R t).card _ t hm
  apply restricted z hz A hc t ht (R t)
  intro h hh
  have low : t ≤ D h := (mem_filter.mp hh).2.1
  simpa only [D,K,I,J,F,mul_one,add_comm h.2] using low

