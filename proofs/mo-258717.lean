import OMAStatements.S_mo_258717
import Mathlib

noncomputable section
open scoped TensorProduct
open MeasureTheory OMA.S_mo_258717

namespace TorusTest

abbrev Pair := UnitAddCircle × UnitAddCircle
abbrev Ambient := C(Pair, ℂ)
abbrev Poly := Polynomial ℂ
abbrev A := ↥bidiskAlgebra
abbrev AP := Submodule.span ℂ (Set.range monomial)
abbrev StrictAP := Submodule.span ℂ (Set.range (fun p : ℕ × ℕ => monomial (p.1+1,p.2+1)))

def sel (n N : ℕ) (i : ℕ) := n*N + 4^i

def supportedOnCurve (N : ℕ) (q : Poly) : Prop :=
  ∀ j, q.coeff j ≠ 0 → ∃ a b : ℕ, j = N*a + (N+1)*b

def boundedOnCircle (p : Poly) (M : ℝ) : Prop :=
  ∀ t : ℂ, ‖t‖ = 1 → ‖p.eval t‖ ≤ M

def gapEstimate (r n N F : ℕ) (D : Poly) : Prop :=
  (∀ j ≤ 2*n*(N+1), D.coeff j = if j = 0 then 1 else 0) ∧
  ∀ q : Poly, supportedOnCurve N q → ∀ M : ℝ, 0 ≤ M →
    (∀ j ≤ F, ‖(D*q).coeff j‖ ≤ M) →
    ∑ b ∈ (Finset.range (n+1)).filter (fun b => ∀ i : Fin r, b ≠ 4^i.val),
      ‖(D*q).coeff (n*N+b)‖ ≤ M / 4

def reads (r n N : ℕ) (D : Poly) (h : Fin r → Poly) : Prop :=
  ∀ i j, (D*h j).coeff (sel n N (Fin.val (i : Fin r))) = if i = j then 1 else 0

def inCone (N j : ℕ) : Prop := ∃ a b : ℕ, j = N*a + (N+1)*b

lemma inCone_digits (N q b : ℕ) (hb : b < N) :
    inCone N (N*q+b) ↔ b ≤ q := by
  constructor
  · rintro ⟨a,c,h⟩
    have h₁ : a+c ≤ q := by
      by_contra! hc
      have := Nat.mul_le_mul_left N (show q+1 ≤ a+c by omega)
      nlinarith
    have := Nat.mul_le_mul_left N h₁
    nlinarith
  · intro h
    refine ⟨q-b,b,?_⟩
    have := congrArg (fun t : ℕ => N*t) (show q-b+b=q by omega)
    nlinarith

lemma inCone_iff (N j : ℕ) (hN : 0 < N) :
    inCone N j ↔ j % N ≤ j / N := by
  have e : N*(j/N)+j%N = j := by
    rw [add_comm, Nat.mod_add_div]
  have h := inCone_digits N (j/N) (j%N) (Nat.mod_lt j hN)
  rw [e] at h
  exact h

lemma inCone_tail (N j : ℕ) (hN : 2 ≤ N) (hj : N*N-N-1 < j) :
    inCone N j := by
  rw [inCone_iff N j (by omega)]
  have hb := Nat.mod_lt j (show 0 < N by omega)
  have hm := Nat.mod_add_div j N
  by_contra! hq
  have h : j/N + 2 ≤ N := by omega
  have := Nat.mul_le_mul_left N h
  rw [mul_add, mul_two] at this
  omega

lemma inCone_gap (N j : ℕ) (hN : 2 ≤ N) (hj : j ≤ N*N-N-1) :
    inCone N (N*N-N-1-j) ↔ ¬ inCone N j := by
  have hm := Nat.mod_add_div j N
  have hp : 0 < N := by omega
  have hb := Nat.mod_lt j hp
  have hq : j/N + 2 ≤ N := by
    by_contra! hh
    have := Nat.mul_le_mul_left N (show N ≤ j/N+1 by omega)
    rw [mul_add, mul_one] at this
    have hnn : N+1 ≤ N*N := by nlinarith
    omega
  have eq : N*N-N-1-j = N*(N-2-j/N)+(N-1-j%N) := by
    have he := congrArg (fun t : ℕ => N*t) (show N-2-j/N+(j/N+2)=N by omega)
    have hnn : N+1 ≤ N*N := by nlinarith
    have h₀ : N*N-N-1-j + j + 1 + N = N*N := by omega
    have h₁ : N-1-j%N + j%N + 1 = N := by omega
    nlinarith
  rw [eq, inCone_digits _ _ _ (by omega), inCone_iff N j hp]
  omega

lemma inCone_unique (N a b c d : ℕ) (ha : a < N+1) (hb : b < N)
    (he : N*a + (N+1)*b = N*c + (N+1)*d) :
    a = c ∧ b = d := by
  have h : c+d ≤ a+b := by
    by_contra! hc
    have := Nat.mul_le_mul_left N (show a+b+1 ≤ c+d by omega)
    nlinarith
  have h' : a+b ≤ c+d := by
    by_contra! hc
    have := Nat.mul_le_mul_left (N+1) (show c+d+1 ≤ a+b by omega)
    nlinarith
  have := congrArg (fun t : ℕ => N*t) (show c+d=a+b by omega)
  have : b = d := by nlinarith
  omega

abbrev Index2 := ℕ × ℕ

def total (a : Index2) := a.1+a.2

def rect (a : Index2) :=
  (Finset.range (a.1+1)) ×ˢ (Finset.range (a.2+1))

def gridPower (a v : Index2) : ℂ := (v.1 : ℂ)^a.1 * (v.2 : ℂ)^a.2

def newton (a b : Index2) : ℂ :=
  (descPochhammer ℂ a.1).coeff b.1 * (descPochhammer ℂ a.2).coeff b.2

lemma rect_iff (a b : Index2) : b ∈ rect a ↔ b.1 ≤ a.1 ∧ b.2 ≤ a.2 := by
  simp [rect, Finset.mem_product]

lemma newton_top (a : Index2) : newton a a = 1 := by
  have h (n : ℕ) : (descPochhammer ℂ n).coeff n = 1 := by
    simpa only [descPochhammer_natDegree] using (monic_descPochhammer ℂ n).coeff_natDegree
  rw [newton, h, h, one_mul]

lemma newton_eval (a v : Index2) :
    ∑ b ∈ rect a, newton a b * gridPower b v =
      (v.1.descFactorial a.1 : ℂ) * (v.2.descFactorial a.2 : ℂ) := by
  have h (m n : ℕ) : (n.descFactorial m : ℂ) =
      ∑ j ∈ Finset.range (m+1), (descPochhammer ℂ m).coeff j * (n : ℂ)^j := by
    rw [← descPochhammer_eval_eq_descFactorial ℂ n m]
    exact Polynomial.eval_eq_sum_range' (by rw [descPochhammer_natDegree]; omega) _
  rw [h, h, Finset.sum_mul_sum, rect, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  dsimp [newton, gridPower]
  ring

lemma newton_zero (a v : Index2) (hv : total v ≤ total a) (hne : v ≠ a) :
    ∑ b ∈ rect a, newton a b * gridPower b v = 0 := by
  rw [newton_eval]
  unfold total at hv
  have : v.1 < a.1 ∨ v.2 < a.2 := by
    rw [Ne, Prod.ext_iff] at hne
    omega
  rcases this with h|h <;> simp [Nat.descFactorial_eq_zero_iff_lt.mpr h]

def gridMatrix (s : Finset Index2) : Matrix (↥s) (↥s) ℂ :=
  fun v a => gridPower a.val v.val

lemma grid_unit (s : Finset Index2) (hs : ∀ a ∈ s, rect a ⊆ s) :
    IsUnit (gridMatrix s) := by
  rw [← Matrix.isUnit_transpose, ← Matrix.mulVec_injective_iff_isUnit]
  intro x y h
  have he (b : Index2) (hb : b ∈ s) :
      ∑ v : ↥s, gridPower b v.val * (x v - y v) = 0 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr (congrFun h ⟨b,hb⟩)
  by_contra hne
  let t := Finset.univ.filter (fun v : ↥s => x v ≠ y v)
  have ht : t.Nonempty := by
    by_contra h0
    apply hne
    funext v
    by_contra hv
    exact h0 ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩⟩
  obtain ⟨a,ha,hmax⟩ := Finset.exists_max_image t (fun v => total v.val) ht
  have hsum : ∑ v : ↥s, (∑ b ∈ rect a.val, newton a.val b * gridPower b v.val) *
      (x v - y v) = 0 := by
    simp_rw [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro b hb
    rw [← Finset.mul_sum, he b (hs a.val a.property hb), mul_zero]
  rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ a)] at hsum
  · rw [newton_eval, Nat.descFactorial_self, Nat.descFactorial_self] at hsum
    have hfac (n : ℕ) : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    exact (Finset.mem_filter.mp ha).2 (sub_eq_zero.mp
      ((mul_eq_zero.mp hsum).resolve_left (mul_ne_zero (hfac _) (hfac _))))
  · intro v hv hv'
    by_cases heq : x v = y v
    · rw [heq, sub_self, mul_zero]
    have hm := hmax v (Finset.mem_filter.mpr ⟨hv,heq⟩)
    rw [newton_zero a.val v.val hm (fun eq => hv' (Subtype.ext eq)), zero_mul]

lemma inverseBound {ι : Type} [Fintype ι] [DecidableEq ι] (V : Matrix ι ι ℂ)
    (hV : IsUnit V) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ι → ℂ, ∀ B : ℝ, 0 ≤ B →
      (∀ v, ‖∑ a, V v a * u a‖ ≤ B) → ∀ a, ‖u a‖ ≤ C * B := by
  refine ⟨∑ a, ∑ v, ‖V⁻¹ a v‖, by positivity, ?_⟩
  intro u B hB h a
  have he : (V⁻¹).mulVec (V.mulVec u) = u := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul V (V.isUnit_iff_isUnit_det.mp hV),
      Matrix.one_mulVec]
  calc
    _ = ‖∑ v, V⁻¹ a v * V.mulVec u v‖ := by
      rw [← Matrix.mulVec_apply_eq_sum, he]
    _ ≤ (∑ v, ‖V⁻¹ a v‖) * B := by
      rw [Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
      intro v _
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (h v) (norm_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (f := fun i => ∑ v, ‖V⁻¹ i v‖)
        (fun _ _ => by positivity) (Finset.mem_univ a)) hB

section
open Polynomial

def tri (m : ℕ) := (rect (m,m)).filter (fun a => total a ≤ m)

lemma mem_tri {a : Index2} {m : ℕ} : a ∈ tri m ↔ total a ≤ m := by
  rw [tri, Finset.mem_filter, rect_iff]
  simp only [total]
  omega

lemma total_add (a b : Index2) : total (a+b) = total a + total b := by
  simp only [total, Prod.fst_add, Prod.snd_add]
  omega

def freq (N : ℕ) (a : Index2) := N*a.1 + (N+1)*a.2

lemma freq_add (N : ℕ) (a b : Index2) : freq N (a+b) = freq N a + freq N b := by
  simp only [freq, Prod.fst_add, Prod.snd_add]
  ring

lemma freq_le (N m : ℕ) (a : Index2) (ha : total a ≤ m) : freq N a ≤ m*(N+1) := by
  unfold total at ha
  unfold freq
  nlinarith [Nat.mul_le_mul_right (N+1) ha]

lemma freq_inj {N : ℕ} {a b : Index2} (ha : total a < N) (h : freq N a = freq N b) :
    a = b := by
  unfold total at ha
  exact Prod.ext_iff.mpr (inCone_unique N a.1 a.2 b.1 b.2 (by omega) (by omega) h)

structure SizeData (n N F : ℕ) : Prop where
  small : 2*n < N
  space : 2*(2*n*(N+1)) < F
  frob : F = N*N-N-1
  big : 2 ≤ N

lemma sizeData {n N F : ℕ} (hN : N = 10*(n+1)) (hF : F = N*N-N-1) :
    SizeData n N F := by
  have h : 2*(2*n*(N+1))+1+N < N*N := by rw [hN]; nlinarith
  constructor <;> omega

def shiftSet (n : ℕ) (b : Index2) :=
  (tri (2*n)).filter (fun g => total b + total g ≤ 2*n)

lemma mem_shift {n : ℕ} {b g : Index2} :
    g ∈ shiftSet n b ↔ total b + total g ≤ 2*n := by
  rw [shiftSet, Finset.mem_filter, mem_tri]
  omega

def moment (s : Finset Index2) (a : Index2) : ℂ :=
  ∑ v : ↥s, gridPower a v.val

lemma moment_add (s : Finset Index2) (a b : Index2) :
    moment s (a+b) = ∑ v : ↥s, gridPower a v.val * gridPower b v.val := by
  apply Finset.sum_congr rfl
  intro v _
  simp only [gridPower, Prod.fst_add, Prod.snd_add, pow_add]
  ring

def mWeight (s : Finset Index2) (n : ℕ) (x : ℝ) (a : Index2) : ℂ :=
  (x : ℂ)^(2*total a) / (x : ℂ)^(4*n+1) * moment s a

def highPoly (s : Finset Index2) (n N F : ℕ) (x : ℝ) : Poly :=
  ∑ a ∈ tri (2*n), Polynomial.monomial (F - freq N a) (mWeight s n x a)

variable {n N F : ℕ}

lemma high_dvd (p : SizeData n N F) (s : Finset Index2) (x : ℝ) :
    (X : Poly)^(F/2+1) ∣ highPoly s n N F x := by
  apply X_pow_dvd_iff.mpr
  intro d hd
  rw [highPoly, finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro a ha
  have := freq_le N _ a (mem_tri.mp ha)
  have := p.space
  rw [coeff_monomial, if_neg (by omega)]

lemma high_low {B : Poly} (hb : (X : Poly)^(F/2+1) ∣ B) (q : Poly) (j : ℕ) (hj : j ≤ F/2) :
    ((1+B)*q).coeff j = q.coeff j := by
  rw [add_mul, one_mul, coeff_add, X_pow_dvd_iff.mp (hb.mul_right q) j (by omega), add_zero]

lemma high_sq {B G : Poly} (hb : (X : Poly)^(F/2+1) ∣ B)
    (hg : (X : Poly)^(F/2+1) ∣ G) : (X : Poly)^(F+1) ∣ B*G := by
  have h := mul_dvd_mul hb hg
  rw [← pow_add] at h
  exact dvd_trans (pow_dvd_pow _ (by omega)) h

lemma gap_coeff (p : SizeData n N F) (s : Finset Index2) (x : ℝ) (b : Index2)
    (hb : freq N b ≤ F) (q : Poly) (hq : supportedOnCurve N q) :
    (highPoly s n N F x * q).coeff (F - freq N b) =
      ∑ g ∈ shiftSet n b, mWeight s n x (b+g) * q.coeff (freq N g) := by
  rw [highPoly, Finset.sum_mul, finsetSum_coeff]
  symm
  refine Finset.sum_of_injOn (fun g => b+g) ?_ ?_ ?_ ?_
  · exact fun _ _ _ _ he => add_left_cancel he
  · intro g hg
    exact mem_tri.mpr ((total_add b g).trans_le (mem_shift.mp hg))
  · intro a ha hn
    have ha' := mem_tri.mp ha
    have hf := freq_le N _ a ha'
    have := p.space
    rw [← C_mul_X_pow_eq_monomial, mul_assoc, coeff_C_mul, coeff_X_pow_mul']
    split
    · rename_i h
      by_cases hq' : q.coeff (F - freq N b - (F - freq N a)) = 0
      · rw [hq', mul_zero]
      obtain ⟨i,j,he⟩ := hq _ hq'
      change F - freq N b - (F - freq N a) = freq N (i,j) at he
      have he' : a = b+(i,j) := freq_inj (ha'.trans_lt p.small) (by rw [freq_add]; omega)
      subst a
      rw [total_add] at ha'
      exact (hn ⟨(i,j),mem_shift.mpr ha',rfl⟩).elim
    · rw [mul_zero]
  · intro g hg
    have ht := mem_shift.mp hg
    have hf := freq_le N (2*n) (b+g) (by rw [total_add]; exact ht)
    rw [freq_add] at hf
    have := p.space
    rw [show F - freq N b = freq N g + (F - freq N (b+g)) by rw [freq_add]; omega,
      coeff_monomial_mul]

end

section

variable {r n N F : ℕ}

def nodes (r n : ℕ) :=
  (tri n).filter (fun a => total a < n ∨ ∀ i : Fin r, a.2 ≠ 4^i.val)

lemma node_deg {a : Index2} (h : a ∈ nodes r n) : total a ≤ n :=
  mem_tri.mp (Finset.mem_filter.mp h).1

lemma node_sub (r n : ℕ) : nodes r n ⊆ tri n :=
  Finset.filter_subset _ _

lemma node_lower (r n : ℕ) : ∀ a ∈ nodes r n, rect a ⊆ nodes r n := by
  intro a ha b hb
  by_cases h : b = a
  · exact h.symm ▸ ha
  have he := rect_iff a b |>.mp hb
  have hu := node_deg ha
  rw [Prod.ext_iff] at h
  have hl : total b < n := by unfold total at *; omega
  exact Finset.mem_filter.mpr ⟨mem_tri.mpr hl.le, Or.inl hl⟩

lemma miss_deg {a : Index2} (h : a ∈ tri n \ nodes r n) : total a = n := by
  obtain ⟨ha,hb⟩ := Finset.mem_sdiff.mp h
  apply le_antisymm (mem_tri.mp ha)
  exact le_of_not_gt (fun hh => hb (Finset.mem_filter.mpr ⟨ha,Or.inl hh⟩))

def jet (a g : Index2) : ℂ := if g ∈ rect a then newton a g else 0

lemma jet_self (a : Index2) : jet a a = 1 := by
  simp [jet, rect_iff, newton_top]

lemma jet_top {a g : Index2} (he : total g = total a) (hne : g ≠ a) : jet a g = 0 := by
  rw [jet, if_neg]
  rw [rect_iff]
  rw [Ne, Prod.ext_iff] at hne
  unfold total at he
  omega

lemma jet_moment {a : Index2} (ha : a ∈ tri n \ nodes r n) (b : Index2) :
    ∑ g ∈ tri n, moment (nodes r n) (b+g) * jet a g = 0 := by
  have ht := miss_deg ha
  have hs : rect a ⊆ tri n := by
    intro g hg
    rw [rect_iff] at hg
    rw [mem_tri]
    unfold total at *
    omega
  rw [← Finset.sum_subset hs (by
    intro g _ hg
    rw [jet, if_neg hg, mul_zero])]
  simp_rw [moment_add, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro v _
  have hv : v.val ≠ a := fun he => (Finset.mem_sdiff.mp ha).2 (he ▸ v.property)
  calc
    _ = gridPower b v.val * (∑ g ∈ rect a, newton a g * gridPower g v.val) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro g hg
      rw [jet, if_pos hg]
      ring
    _ = 0 := by rw [newton_zero a v.val ((node_deg v.property).trans_eq ht.symm) hv, mul_zero]

lemma nodeBound (r n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Index2 → ℂ, ∀ M : ℝ, 0 ≤ M →
      (∀ b ∈ nodes r n, ‖∑ g ∈ tri n, moment (nodes r n) (b+g) * u g‖ ≤ M) →
      ∀ a ∈ nodes r n, total a = n → ‖u a‖ ≤ C*M := by
  let s := nodes r n
  let V := gridMatrix s
  have hu : IsUnit V := grid_unit s (node_lower r n)
  obtain ⟨C,hC,h⟩ := inverseBound (V.transpose * V) (((Matrix.isUnit_transpose V).mpr hu).mul hu)
  refine ⟨C,hC,?_⟩
  intro u M hM he a ha hat
  let t := tri n \ s
  let w (g : Index2) := u g - ∑ i ∈ t, u i * jet i g
  have hw (g : Index2) (hg : total g = n) :
      w g = if g ∈ t then 0 else u g := by
    have hzero (i : Index2) (hi : i ∈ t) (hne : i ≠ g) : u i * jet i g = 0 := by
      rw [jet_top (hg.trans (miss_deg hi).symm) (Ne.symm hne), mul_zero]
    dsimp only [w]
    split
    · rename_i hgt
      rw [Finset.sum_eq_single_of_mem g hgt hzero, jet_self, mul_one, sub_self]
    · rename_i hgt
      rw [Finset.sum_eq_zero (fun i hi => hzero i hi (by rintro rfl; contradiction)), sub_zero]
  have hw' (b : ↥s) :
      ∑ g : ↥s, (V.transpose * V) b g * w g.val =
        ∑ g ∈ tri n, moment s (b.val+g) * u g := by
    calc
      _ = ∑ g ∈ s, moment s (b.val+g) * w g := by
        rw [← Finset.sum_coe_sort s]
        apply Finset.sum_congr rfl
        intro g _
        rw [Matrix.mul_apply, moment_add]
        rfl
      _ = ∑ g ∈ tri n, moment s (b.val+g) * w g := by
        apply Finset.sum_subset (node_sub r n)
        intro g hg hn
        have ht : g ∈ t := Finset.mem_sdiff.mpr ⟨hg,hn⟩
        rw [hw g (miss_deg ht), if_pos ht, mul_zero]
      _ = _ := by
        simp only [w, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
        suffices hh : ∑ g ∈ tri n, ∑ i ∈ t, moment s (b.val+g) * (u i * jet i g) = 0 by
          rw [hh, sub_zero]
        rw [Finset.sum_comm]
        apply Finset.sum_eq_zero
        intro i hi
        simp_rw [mul_left_comm (moment s (b.val+_)) (u i)]
        rw [← Finset.mul_sum, jet_moment hi, mul_zero]
  have hu' := h (fun g => w g.val) M hM
    (fun b => by rw [hw' b]; exact he b.val b.property) ⟨a,ha⟩
  change ‖w a‖ ≤ C*M at hu'
  rwa [hw a hat, if_neg (fun h' => (Finset.mem_sdiff.mp h').2 ha)] at hu'

end

section
open Polynomial

lemma linearPowMod (Z B : Poly) (h : Z ∣ B^2) (k : ℕ) :
    Z ∣ (1+B)^k - (1+(k : Poly)*B) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ]
    convert dvd_add (ih.mul_right (1+B)) (h.mul_left (k : Poly)) using 1
    ring

lemma regularNorm (u : ℂ) (k : ℕ) (hu : ‖u‖ < 1) (hk : (k : ℝ)*‖u‖^2 ≤ 1/4) :
    ‖(1+u)^k * (1+ -u)^k‖ ≤ 4/3 := by
  have hu' : 0 ≤ 1-‖u‖^2 := by nlinarith [norm_nonneg u]
  have h1 : (3:ℝ)/4 ≤ (1-‖u‖^2)^k := by
    rw [sub_eq_add_neg]
    exact le_trans (by linarith) (one_add_mul_le_pow (show -2 ≤ -‖u‖^2 by linarith) k)
  have h2 : (1-‖u‖^2)^k * (1+‖u‖^2)^k ≤ 1 := by
    rw [← mul_pow]
    apply pow_le_one₀ (by positivity)
    nlinarith [sq_nonneg (‖u‖^2)]
  rw [← mul_pow, show (1+u)*(1+ -u) = 1-u^2 by ring, norm_pow]
  have h3 := norm_sub_le (1 : ℂ) (u^2)
  rw [norm_one, norm_pow] at h3
  refine (pow_le_pow_left₀ (norm_nonneg _) h3 k).trans ?_
  linarith only [h2, mul_le_mul_of_nonneg_right h1 (show 0 ≤ (1+‖u‖^2)^k by positivity)]

lemma scaledSmall (K : ℝ) (k : ℕ) (hk : K + 4*K^2 + 1 < (k : ℝ)) (z : ℂ) (hz : ‖z‖ ≤ K) :
    ‖(k : ℂ)⁻¹ * z‖ < 1 ∧ (k : ℝ)*‖(k : ℂ)⁻¹ * z‖^2 ≤ 1/4 := by
  have hp : 0 < (k : ℝ) := by nlinarith [norm_nonneg z]
  rw [norm_mul, norm_inv, Complex.norm_natCast, mul_comm, ← div_eq_mul_inv]
  constructor
  · rw [div_lt_one hp]
    nlinarith
  · rw [div_pow]
    have h : ‖z‖^2 ≤ K^2 := pow_le_pow_left₀ (norm_nonneg _) hz 2
    have h' : 4 * ‖z‖^2 ≤ (k : ℝ) := by nlinarith [norm_nonneg z]
    field_simp
    <;> nlinarith

lemma regularize (B Z : Poly) (h : Z ∣ B^2) :
    ∃ D A' : Poly, Z ∣ D - (1+B) ∧ Z ∣ A' - (1-B) ∧
      (∀ z : ℂ, ‖z‖ ≤ 1 → D.eval z ≠ 0) ∧
      ∀ z : ℂ, ‖z‖ ≤ 1 → ‖D.eval z * A'.eval z‖ ≤ 4/3 := by
  obtain ⟨x,_,hmax⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_isMaxOn
    ⟨0, by simp⟩ (show Continuous (fun t => ‖B.eval t‖) by fun_prop).continuousOn
  let K := ‖B.eval x‖
  obtain ⟨k,hk⟩ := exists_nat_gt (K + 4*K^2 + 1)
  have hk' : k ≠ 0 := by
    intro he
    rw [he, Nat.cast_zero] at hk
    have hK : 0 ≤ K := norm_nonneg _
    nlinarith
  let Q := C (k : ℂ)⁻¹ * B
  have hQ : Z ∣ Q^2 := by
    rw [show Q = C (k : ℂ)⁻¹ * B from rfl, mul_pow]
    exact h.mul_left _
  have he : (k : Poly)*Q = B := by
    change (k : Poly)*(C (k : ℂ)⁻¹ * B) = B
    rw [← mul_assoc, ← map_natCast (C : ℂ →+* Poly), ← map_mul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hk'), map_one, one_mul]
  have hq (z : ℂ) (hz : ‖z‖ ≤ 1) :
      ‖Q.eval z‖ < 1 ∧ (k : ℝ)*‖Q.eval z‖^2 ≤ 1/4 := by
    dsimp only [Q]
    rw [eval_mul, eval_C]
    exact scaledSmall K k hk _ (hmax (show z ∈ Metric.closedBall (0 : ℂ) 1 by simpa using hz))
  refine ⟨(1+Q)^k,(1+ -Q)^k, ?_, ?_, ?_, ?_⟩
  · simpa only [he] using linearPowMod Z Q hQ k
  · have he' : Z ∣ (-Q)^2 := by simpa using hQ
    simpa only [mul_neg, he, sub_eq_add_neg] using linearPowMod Z (-Q) he' k
  · intro z hz
    rw [eval_pow, eval_add, eval_one]
    apply pow_ne_zero
    intro h0
    have hu := (hq z hz).1
    rw [eq_neg_of_add_eq_zero_right h0, norm_neg, norm_one] at hu
    exact hu.false
  · intro z hz
    rw [eval_pow, eval_pow, eval_add, eval_add, eval_one, eval_neg]
    exact regularNorm _ _ (hq z hz).1 (hq z hz).2

end

section
open Polynomial

lemma coeffEqMod {F : ℕ} {p q : Poly} (h : X^(F+1) ∣ p-q)
    (j : ℕ) (hj : j ≤ F) : p.coeff j = q.coeff j := by
  have := X_pow_dvd_iff.mp h j (by omega)
  rwa [coeff_sub, sub_eq_zero] at this

lemma regularizeData (r n N F : ℕ)
    (hn : n = 4^r) (hN : N = 10*(n+1)) (hF : F = N*N-N-1)
    (B : Poly) (G : Fin r → Poly)
    (hB : X^(F+1) ∣ B^2)
    (hg : gapEstimate r n N F (1+B))
    (hrd : ∀ i j, (G j).coeff (sel n N (Fin.val (i : Fin r))) = if i = j then 1 else 0)
    (hs : ∀ i, ∀ j ≤ F, ¬ inCone N j → ((1-B)*G i).coeff j = 0)
    (hnorm : ∀ i, boundedOnCircle (G i) (3/2)) :
    ∃ (D : Poly) (h : Fin r → Poly), D.coeff 0 = 1 ∧
      (∀ z : ℂ, ‖z‖ ≤ 1 → D.eval z ≠ 0) ∧ gapEstimate r n N F D ∧
      reads r n N D h ∧ ∀ i, supportedOnCurve N (h i) ∧ boundedOnCircle (D*h i) 2 := by
  obtain ⟨D,A',hD,hA,hz,hb⟩ := regularize B (X^(F+1)) hB
  have hmax : 2*n*(N+1) ≤ F := by
    have : 2*n*(N+1)+1+N ≤ N*N := by rw [hN]; nlinarith
    omega
  have hsmall : n*N+n ≤ F := by nlinarith
  have hd : ∀ q : Poly, ∀ j ≤ F, (D*q).coeff j = ((1+B)*q).coeff j := by
    intro q j hj
    apply coeffEqMod _ j hj
    rw [← sub_mul]
    exact hD.mul_right _
  have hlow : ∀ j ≤ 2*n*(N+1), D.coeff j = if j = 0 then 1 else 0 :=
    fun j hj => (coeffEqMod hD j (hj.trans hmax)).trans (hg.1 j hj)
  have hprod : X^(F+1) ∣ D*A'-1 := by
    rw [show D*A'-1 = (D-(1+B))*A'+(1+B)*(A'-(1-B)) - B^2 by ring]
    exact dvd_sub (dvd_add (hD.mul_right _) (hA.mul_left _)) hB
  refine ⟨D,fun i => A'*G i, by simpa using hlow 0 (by omega),hz,⟨hlow,?_⟩,?_,?_⟩
  · intro q hq M hM h
    refine le_trans (le_of_eq ?_) (hg.2 q hq M hM (fun j hj => ?_))
    · apply Finset.sum_congr rfl
      intro j hj
      have := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
      rw [hd q (n*N+j) (by omega)]
    · rw [← hd q j hj]
      exact h j hj
  · intro i j
    refine Eq.trans ?_ (hrd i j)
    have := pow_lt_pow_right₀ (show 1 < (4:ℕ) by norm_num) i.isLt
    refine coeffEqMod (F := F) ?_ _ (by unfold sel; omega)
    rw [← mul_assoc, show D*A'*G j - G j = (D*A'-1)*G j by ring]
    exact hprod.mul_right _
  · intro i
    constructor
    · intro j hj
      by_cases hj' : j ≤ F
      · by_contra hh
        apply hj
        refine Eq.trans ?_ (hs i j hj' hh)
        refine coeffEqMod (F := F) ?_ j hj'
        rw [← sub_mul]
        exact hA.mul_right _
      · exact inCone_tail N j (by omega) (by omega)
    · intro z h
      rw [← mul_assoc, eval_mul, eval_mul, norm_mul]
      have hu := hb z h.le
      have hv := hnorm i z h
      exact (mul_le_mul hu hv (norm_nonneg _) (by norm_num)).trans (by norm_num)

end

section
open Polynomial
variable {r n N F : ℕ} {x M : ℝ}

def scaledCoeff (N : ℕ) (x : ℝ) (q : Poly) (g : Index2) :=
  (x : ℂ)^(2*total g) * q.coeff (freq N g)

lemma scaled_gap (p : SizeData n N F) (s : Finset Index2) (hx : 0 < x)
    (b : Index2) (hb : total b ≤ n) (q : Poly) (hq : supportedOnCurve N q) :
    ∑ g ∈ shiftSet n b, moment s (b+g) * scaledCoeff N x q g =
    (x : ℂ)^(4*n+1-2*total b) *
      ((1+highPoly s n N F x)*q).coeff (F - freq N b) := by
  have hb' : freq N b ≤ F := by
    have := freq_le N (2*n) b (by omega)
    have := p.space
    omega
  have hzero : q.coeff (F - freq N b) = 0 := by
    by_contra h
    have hh : inCone N (F - freq N b) := hq _ h
    rw [p.frob, inCone_gap N _ p.big (p.frob ▸ hb')] at hh
    exact hh ⟨b.1,b.2,rfl⟩
  rw [add_mul, one_mul, coeff_add, hzero, zero_add, gap_coeff p s x b hb' q hq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro g _
  have hne : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  rw [scaledCoeff, mWeight, total_add, mul_add, pow_add, pow_sub₀ _ hne (by omega)]
  field_simp

lemma low_control (p : SizeData n N F) (s : Finset Index2) (q : Poly)
    (h : ∀ j ≤ F, ‖((1+highPoly s n N F x)*q).coeff j‖ ≤ M)
    (g : Index2) (hg : total g ≤ 2*n) : ‖q.coeff (freq N g)‖ ≤ M := by
  have := freq_le N _ g hg
  have := p.space
  rw [← high_low (high_dvd p s x) q _ (by omega)]
  exact h _ (by omega)

def rowCost (s : Finset Index2) (n : ℕ) (b : Index2) :=
  ∑ g ∈ tri (2*n), ‖moment s (b+g)‖

lemma pow_norm_real (hx : 0 < x) (k : ℕ) : ‖(x : ℂ)^k‖ = x^k := by
  rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx]

lemma moment_bound (p : SizeData n N F) (s : Finset Index2) (hx : 0 < x) (hx' : x ≤ 1)
    (q : Poly) (hq : supportedOnCurve N q) (hM : 0 ≤ M)
    (h : ∀ j ≤ F, ‖((1+highPoly s n N F x)*q).coeff j‖ ≤ M)
    (b : Index2) (hb : total b ≤ n) :
    ‖∑ g ∈ tri n, moment s (b+g) * scaledCoeff N x q g‖ ≤
      (1+rowCost s n b) * (x^(2*n+1)*M) := by
  let f (g : Index2) := moment s (b+g) * scaledCoeff N x q g
  have hs : tri n ⊆ shiftSet n b :=
    fun g hg => mem_shift.mpr (by have := mem_tri.mp hg; omega)
  have hsum : ‖∑ g ∈ shiftSet n b, f g‖ ≤ x^(2*n+1)*M := by
    dsimp only [f]
    rw [scaled_gap p s hx b hb q hq, norm_mul, pow_norm_real hx]
    exact mul_le_mul (pow_le_pow_of_le_one hx.le hx' (by omega)) (h _ (by omega))
      (norm_nonneg _) (by positivity)
  have ht : ‖∑ g ∈ shiftSet n b \ tri n, f g‖ ≤ rowCost s n b * (x^(2*n+1)*M) := by
    rw [rowCost, Finset.sum_mul]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)))
    · intro g hg
      have hg' := mem_shift.mp (Finset.mem_sdiff.mp hg).1
      have hl := mt mem_tri.mpr (Finset.mem_sdiff.mp hg).2
      dsimp only [f,scaledCoeff]
      rw [norm_mul, norm_mul, pow_norm_real hx]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact mul_le_mul (pow_le_pow_of_le_one hx.le hx' (by omega))
        (low_control p s q h g (by omega)) (norm_nonneg _) (by positivity)
    · exact fun g hg => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hg).1).1
  have he : ∑ g ∈ tri n, f g =
      (∑ g ∈ shiftSet n b, f g) - ∑ g ∈ shiftSet n b \ tri n, f g := by
    rw [← Finset.sum_sdiff hs, add_sub_cancel_left]
  change ‖∑ g ∈ tri n, f g‖ ≤ _
  rw [he, add_mul, one_mul]
  exact (norm_sub_le _ _).trans (add_le_add hsum ht)

end

section
open Polynomial
variable {n N F : ℕ}

def allCosts (s : Finset Index2) (n : ℕ) :=
  ∑ b ∈ s, rowCost s n b

lemma allCosts_nonneg (s : Finset Index2) (n : ℕ) : 0 ≤ allCosts s n := by
  unfold allCosts rowCost
  positivity

lemma high_estimate (p : SizeData n N F) (r : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ x : ℝ, 0 < x → x ≤ 1 → A*x ≤ 1/4 →
      gapEstimate r n N F (1+highPoly (nodes r n) n N F x) := by
  let s := nodes r n
  let t := (Finset.range (n+1)).filter (fun b => ∀ i : Fin r, b ≠ 4^i.val)
  obtain ⟨C,hC,h⟩ := nodeBound r n
  let K := 1+allCosts s n
  have hK : 0 ≤ K := add_nonneg zero_le_one (allCosts_nonneg s n)
  refine ⟨t.card * (C*K), by positivity, ?_⟩
  intro x hx hx' hA
  have hB := high_dvd p s x
  have hspace := p.space
  constructor
  · intro j hj
    rw [coeff_add, coeff_one, X_pow_dvd_iff.mp hB j (by omega), add_zero]
  intro q hq M hM hb
  have hl (b : Index2) (hmem : b ∈ s) :
      ‖∑ g ∈ tri n, moment s (b+g) * scaledCoeff N x q g‖ ≤ K*(x^(2*n+1)*M) := by
    refine (moment_bound p s hx hx' q hq hM hb b (node_deg hmem)).trans ?_
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact add_le_add le_rfl (Finset.single_le_sum (f := rowCost s n)
      (fun _ _ => by unfold rowCost; positivity) hmem)
  have hm := h (scaledCoeff N x q) (K*(x^(2*n+1)*M)) (by positivity) hl
  have hterm (b : ℕ) (hb' : b ∈ t) :
      ‖((1+highPoly s n N F x)*q).coeff (n*N+b)‖ ≤ C*K*x*M := by
    obtain ⟨hb₁,hb₂⟩ := Finset.mem_filter.mp hb'
    have hb₃ := Finset.mem_range.mp hb₁
    have hd : total (n-b,b) = n := by simp only [total]; omega
    have hs : (n-b,b) ∈ s := Finset.mem_filter.mpr ⟨mem_tri.mpr hd.le,Or.inr hb₂⟩
    have hf : freq N (n-b,b) = n*N+b := by
      have := congrArg (fun k : ℕ => N*k) (show n-b+b=n by omega)
      simp only [freq]
      nlinarith
    have hj := freq_le N (2*n) (n-b,b) (by omega)
    rw [hf] at hj
    have hh := hm _ hs hd
    rw [scaledCoeff, hd, hf, norm_mul, pow_norm_real hx, pow_succ] at hh
    rw [high_low hB q _ (by omega)]
    apply (mul_le_mul_iff_right₀ (show 0 < x^(2*n) by positivity)).mp
    exact hh.trans_eq (by ring)
  calc
    _ ≤ ∑ _b ∈ t, C*K*x*M := Finset.sum_le_sum hterm
    _ = (t.card * (C*K) * x) * M := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ M / 4 := by linarith only [mul_le_mul_of_nonneg_right hA hM]

end

section
open Polynomial
variable {r n N F : ℕ} {x : ℝ}

def seed (n N : ℕ) (x : ℝ) (a : Index2) : Poly :=
  ∑ g ∈ tri n, Polynomial.monomial (freq N g)
    ((x : ℂ)^(2*n-2*total g) * jet a g)

lemma seed_support (n N : ℕ) (x : ℝ) (a : Index2) :
    supportedOnCurve N (seed n N x a) := by
  intro j hj
  by_contra hn
  apply hj
  rw [seed, finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro g _
  rw [coeff_monomial, if_neg (fun h => hn ⟨g.1,g.2,h.symm⟩)]

lemma seed_coeff (p : SizeData n N F) (x : ℝ) (a g : Index2) (hg : total g ≤ 2*n) :
    (seed n N x a).coeff (freq N g) =
      if total g ≤ n then (x : ℂ)^(2*n-2*total g) * jet a g else 0 := by
  rw [seed, finsetSum_coeff]
  have he (v : Index2) (hv : v ∈ tri n) (hne : v ≠ g) : freq N v ≠ freq N g :=
    fun h => hne (freq_inj (lt_of_le_of_lt (mem_tri.mp hv) (by have := p.small; omega)) h)
  split
  · rename_i h
    rw [Finset.sum_eq_single_of_mem g (mem_tri.mpr h), coeff_monomial, if_pos rfl]
    intro v hv hne
    rw [coeff_monomial, if_neg (he v hv hne)]
  · rename_i h
    apply Finset.sum_eq_zero
    intro v hv
    rw [coeff_monomial, if_neg (he v hv (by rintro rfl; exact h (mem_tri.mp hv)))]

lemma seed_small_gap (p : SizeData n N F) (hx : 0 < x) {a : Index2}
    (ha : a ∈ tri n \ nodes r n) (b : Index2) (hb : total b ≤ n) :
    (highPoly (nodes r n) n N F x * seed n N x a).coeff (F - freq N b) = 0 := by
  have hf := freq_le N (2*n) b (by omega)
  have := p.space
  rw [gap_coeff p _ x b (by omega) _ (seed_support _ _ _ _)]
  have hs : tri n ⊆ shiftSet n b :=
    fun g hg => mem_shift.mpr (by have := mem_tri.mp hg; omega)
  rw [← Finset.sum_subset hs (by
    intro g hg hn
    have hu := mem_shift.mp hg
    rw [seed_coeff p _ _ _ (by omega), if_neg (mt mem_tri.mpr hn), mul_zero])]
  calc
    _ = ((x : ℂ)^(2*total b+2*n)/(x : ℂ)^(4*n+1)) *
        ∑ g ∈ tri n, moment (nodes r n) (b+g) * jet a g := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro g hg
      have hd := mem_tri.mp hg
      have hne : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
      rw [seed_coeff p _ _ _ (by omega), if_pos hd, mWeight, total_add, mul_add, pow_add,
        pow_add, pow_sub₀ _ hne (by omega)]
      field_simp
      rw [pow_add]
      ring
    _ = 0 := by rw [jet_moment ha, mul_zero]

end

section
open Polynomial
variable {r n N F : ℕ} {x : ℝ}

lemma seed_bound (N : ℕ) (hx : 0 < x) (hx' : x ≤ 1) {a : Index2} (ha : total a = n)
    (z : ℂ) (hz : ‖z‖ = 1) :
    ‖(seed n N x a).eval z‖ ≤ 1 + (∑ g ∈ tri n, ‖jet a g‖) * x := by
  rw [seed, eval_finsetSum, Finset.sum_mul]
  have h1 : (1:ℝ) = ∑ g ∈ tri n, if g = a then (1:ℝ) else 0 := by
    simp [mem_tri, ha]
  rw [h1, ← Finset.sum_add_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro g hg
  rw [eval_monomial, norm_mul, norm_pow, hz, one_pow, mul_one, norm_mul, pow_norm_real hx]
  by_cases h : g = a
  · subst g
    rw [ha, Nat.sub_self, pow_zero, jet_self, norm_one, if_pos rfl]
    linarith
  rw [if_neg h, zero_add, mul_comm]
  have hd := mem_tri.mp hg
  rcases hd.eq_or_lt with he|hl
  · rw [jet_top (he.trans ha.symm) h, norm_zero, zero_mul, zero_mul]
  · exact mul_le_mul_of_nonneg_left (pow_le_of_le_one hx.le hx' (by omega)) (norm_nonneg _)

lemma large_gap_term (p : SizeData n N F) (s : Finset Index2)
    (hx : 0 < x) (hx' : x ≤ 1) (a b : Index2) (hb : n < total b)
    (g : Index2) (hg : g ∈ shiftSet n b) :
    ‖mWeight s n x (b+g) * (seed n N x a).coeff (freq N g)‖ ≤
      ‖moment s (b+g) * jet a g‖ * x := by
  have hd := mem_shift.mp hg
  have hne : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have he : mWeight s n x (b+g) * (seed n N x a).coeff (freq N g) =
      moment s (b+g) * jet a g * (x : ℂ)^(2*total b-(2*n+1)) := by
    rw [seed_coeff p _ _ _ (by omega), if_pos (by omega), mWeight, total_add, mul_add,
      pow_add, pow_sub₀ _ hne (show 2*total g ≤ 2*n by omega),
      pow_sub₀ _ hne (show 2*n+1 ≤ 2*total b by omega),
      show 4*n+1 = 2*n+(2*n+1) by omega, pow_add]
    field_simp
  rw [he, norm_mul, pow_norm_real hx]
  exact mul_le_mul_of_nonneg_left (pow_le_of_le_one hx.le hx' (by omega)) (norm_nonneg _)

def gapCost (s : Finset Index2) (n : ℕ) (a b : Index2) : ℝ :=
  ∑ g ∈ shiftSet n b, ‖moment s (b+g) * jet a g‖

lemma seed_gap_bound (p : SizeData n N F) (hx : 0 < x) (hx' : x ≤ 1) {a : Index2}
    (ha : a ∈ tri n \ nodes r n) (b : Index2) (hb : freq N b ≤ F) :
    ‖(highPoly (nodes r n) n N F x * seed n N x a).coeff (F - freq N b)‖ ≤
      gapCost (nodes r n) n a b * x := by
  rw [gapCost, Finset.sum_mul]
  rcases le_or_gt (total b) n with h|h
  · rw [seed_small_gap p hx ha b h, norm_zero]
    positivity
  rw [gap_coeff p _ x b hb _ (seed_support _ _ _ _)]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum (large_gap_term p _ hx hx' a b h))

def holes (N F : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (F+1)).filter (fun j => ¬ inCone N j)

lemma mem_holes {j : ℕ} : j ∈ holes N F ↔ j ≤ F ∧ ¬ inCone N j := by
  classical
  simp [holes]

def spill (N F : ℕ) (u : Poly) : Poly :=
  ∑ j ∈ holes N F, Polynomial.monomial j (u.coeff j)

lemma spill_coeff (N F : ℕ) (u : Poly) (j : ℕ) :
    (spill N F u).coeff j = if j ∈ holes N F then u.coeff j else 0 := by
  simp only [spill, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq']

lemma spill_dvd {u : Poly} (h : (X : Poly)^(F/2+1) ∣ u) :
    (X : Poly)^(F/2+1) ∣ spill N F u := by
  apply X_pow_dvd_iff.mpr
  intro j hj
  rw [spill_coeff, X_pow_dvd_iff.mp h j hj, ite_self]

lemma spill_support {B : Poly} (hb : (X : Poly)^(F/2+1) ∣ B)
    (q : Poly) (hq : supportedOnCurve N q) (j : ℕ) (hj : j ≤ F) (hn : ¬ inCone N j) :
    ((1-B)*(q+spill N F (B*q))).coeff j = 0 := by
  have hz : q.coeff j = 0 := by
    by_contra h
    exact hn (hq _ h)
  have hd := high_sq hb (spill_dvd (N := N) (hb.mul_right q))
  rw [sub_mul, one_mul, mul_add B, coeff_sub, coeff_add, coeff_add, hz,
    spill_coeff, if_pos (mem_holes.mpr ⟨hj,hn⟩), X_pow_dvd_iff.mp hd j (by omega)]
  ring

end

section
open Polynomial
variable {r n N F : ℕ} {x : ℝ}

lemma hole_pair (p : SizeData n N F) {j : ℕ} (hj : j ∈ holes N F) :
    ∃ b : Index2, freq N b ≤ F ∧ F - freq N b = j := by
  obtain ⟨h,hj'⟩ := mem_holes.mp hj
  have hh : inCone N (F-j) := by
    rw [p.frob, inCone_gap N _ p.big (p.frob ▸ h)]
    exact hj'
  obtain ⟨u,v,hu⟩ := hh
  change F-j = freq N (u,v) at hu
  exact ⟨(u,v),by omega,by omega⟩

def trial (r n N F : ℕ) (x : ℝ) (a : Index2) :=
  seed n N x a + spill N F (highPoly (nodes r n) n N F x * seed n N x a)

lemma trial_bound (p : SizeData n N F) {a : Index2} (ha : a ∈ tri n \ nodes r n) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : ℝ, 0 < x → x ≤ 1 →
      boundedOnCircle (trial r n N F x a) (1+K*x) := by
  choose d hd hd' using (fun j : ↥(holes N F) => hole_pair p j.property)
  let s := nodes r n
  let C := ∑ j : ↥(holes N F), gapCost s n a (d j)
  have hC : 0 ≤ C := by unfold C gapCost; positivity
  refine ⟨(∑ g ∈ tri n, ‖jet a g‖)+C, by positivity, ?_⟩
  intro x hx hx' z hz
  rw [trial, eval_add, add_mul, ← add_assoc]
  refine (norm_add_le _ _).trans (add_le_add (seed_bound N hx hx' (miss_deg ha) z hz) ?_)
  rw [spill, eval_finsetSum, ← Finset.sum_coe_sort (holes N F)]
  unfold C
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro j _
  rw [eval_monomial, norm_mul, norm_pow, hz, one_pow, mul_one]
  simpa only [hd' j] using seed_gap_bound p hx hx' ha (d j) (hd j)

def special (n i : ℕ) : Index2 := (n-4^i,4^i)

lemma special_mem (hn : n = 4^r) (i : Fin r) :
    special n i.val ∈ tri n \ nodes r n := by
  have hi := pow_lt_pow_right₀ (show 1 < (4:ℕ) by norm_num) i.isLt
  have hd : total (special n i.val) = n := by simp only [special,total]; omega
  apply Finset.mem_sdiff.mpr
  refine ⟨mem_tri.mpr hd.le,?_⟩
  intro h
  exact ((Finset.mem_filter.mp h).2.resolve_left (by omega)) i rfl

lemma trial_reads (p : SizeData n N F) (hn : n = 4^r) (x : ℝ) (i j : Fin r) :
    (trial r n N F x (special n j.val)).coeff (sel n N i.val) = if i = j then 1 else 0 := by
  have hd := miss_deg (special_mem hn i)
  have hj := miss_deg (special_mem hn j)
  have hf : sel n N i.val = freq N (special n i.val) := by
    have he := congrArg (fun k : ℕ => N*k) hd
    simp only [total,special] at he
    simp only [freq,special,sel]
    nlinarith
  have hn' : freq N (special n i.val) ∉ holes N F := fun h =>
    (mem_holes.mp h).2 ⟨(special n i.val).1,(special n i.val).2,rfl⟩
  rw [hf, trial, coeff_add, spill_coeff, if_neg hn', add_zero,
    seed_coeff p _ _ _ (by omega), if_pos hd.le, hd, Nat.sub_self, pow_zero, one_mul]
  split
  · rename_i h
    subst j
    exact jet_self _
  · rename_i h
    apply jet_top (hd.trans hj.symm)
    intro he
    exact h (Fin.ext (pow_right_injective₀ (by norm_num : (0:ℕ) < 4)
      (by norm_num) (congrArg Prod.snd he)))

end

lemma small_param (A K : ℝ) (hA : 0 ≤ A) (hK : 0 ≤ K) :
    ∃ x : ℝ, 0 < x ∧ x ≤ 1 ∧ A*x ≤ 1/4 ∧ K*x ≤ 1/2 := by
  let x := (1+4*A+2*K)⁻¹
  have hx : 0 < x := by unfold x; positivity
  have he : (1+4*A+2*K)*x = 1 := mul_inv_cancel₀ (by positivity)
  have := mul_nonneg hA hx.le
  have := mul_nonneg hK hx.le
  exact ⟨x,hx,by linarith,by linarith,by linarith⟩

theorem interpolation (r : ℕ) (hr : 0 < r) (n N F : ℕ)
    (hn : n = 4^r) (hN : N = 10*(n+1)) (hF : F = N*N-N-1) :
    ∃ (D : Poly) (h : Fin r → Poly), D.coeff 0 = 1 ∧
      (∀ z : ℂ, ‖z‖ ≤ 1 → D.eval z ≠ 0) ∧ gapEstimate r n N F D ∧
      reads r n N D h ∧ ∀ i, supportedOnCurve N (h i) ∧ boundedOnCircle (D*h i) 2 := by
  have p := sizeData hN hF
  obtain ⟨A,hA,he⟩ := high_estimate p r
  choose K hK hk using (fun i : Fin r => trial_bound p (special_mem hn i))
  obtain ⟨x,hx,hx',h1,h2⟩ := small_param A (∑ i, K i) hA (Finset.sum_nonneg (fun i _ => hK i))
  let B := highPoly (nodes r n) n N F x
  have hb := high_dvd p (nodes r n) x
  apply regularizeData r n N F hn hN hF B
    (fun j => trial r n N F x (special n j.val)) (by rw [sq]; exact high_sq hb hb)
    (he x hx hx' h1) (trial_reads p hn x)
  · intro i
    exact spill_support hb _ (seed_support _ _ _ _)
  · intro i z hz
    refine (hk i x hx hx' z hz).trans ?_
    have h := Finset.single_le_sum (f := K) (fun i _ => hK i) (Finset.mem_univ i)
    linarith only [h2,mul_le_mul_of_nonneg_right h hx.le]

def toral (W : Poly) : Prop :=
  ∃ (l : ℕ) (u : Fin l → ℂ), Function.Injective u ∧ (∀ i, ‖u i‖ = 1) ∧
    W = ∏ i, (1 - Polynomial.C (u i) * Polynomial.X)

open scoped ComplexConjugate

lemma reflected_difference (c z : ℂ) :
    ‖1-c*z‖^2 - ‖z-conj c‖^2 = (1-‖c‖^2)*(1-‖z‖^2) := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
    Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im,
    Complex.one_re, Complex.one_im]
  ring

lemma reflected_inside (c z : ℂ) (hc : ‖c‖ < 1) (hz : ‖z‖ ≤ 1) :
    ‖z - conj c‖ ≤ ‖1 - c*z‖ := by
  have hc' : 0 ≤ 1 - ‖c‖^2 := by nlinarith [norm_nonneg c]
  have hz' : 0 ≤ 1 - ‖z‖^2 := by nlinarith [norm_nonneg z]
  nlinarith [reflected_difference c z, mul_nonneg hc' hz', norm_nonneg (1-c*z)]

lemma reflected_outside (c z : ℂ) (hc : ‖c‖ < 1) (hz : 1 < ‖z‖) :
    ‖1 - c*z‖ < ‖z - conj c‖ := by
  have hc' : 0 < 1 - ‖c‖^2 := by nlinarith [norm_nonneg c]
  have hz' : 0 < ‖z‖^2 - 1 := by nlinarith
  nlinarith [reflected_difference c z, mul_pos hc' hz', norm_nonneg (z - conj c)]

section
open Polynomial
open scoped ComplexConjugate

lemma factoredLinear (D : Poly) (h0 : D.coeff 0 = 1) :
    ∃ (l : ℕ) (c : Fin l → ℂ), (∀ i, c i ≠ 0 ∧ D.eval (c i)⁻¹ = 0) ∧
      D = ∏ i, (1 - C (c i) * X) := by
  let v := D.roots.toList
  let a := v.get
  have ha : ∀ i, D.eval (a i) = 0 := by
    intro i
    have hmem : a i ∈ D.roots := Multiset.mem_toList.mp (List.get_mem v i)
    exact (mem_roots'.mp hmem).2
  rw [coeff_zero_eq_eval_zero] at h0
  have hne : ∀ i, a i ≠ 0 := by
    intro i hi
    have h := ha i
    rw [hi, h0] at h
    exact one_ne_zero h
  refine ⟨v.length, fun i => (a i)⁻¹, fun i => ⟨inv_ne_zero (hne i), by simpa using ha i⟩, ?_⟩
  have hD : D = C D.leadingCoeff * ∏ i, (X - C (a i)) := by
    have hprod : (D.roots.map (fun z => X - C z)).prod = ∏ i, (X - C (a i)) := by
      rw [← Multiset.prod_map_toList]
      change (v.map (fun z => X - C z)).prod = _
      conv_lhs => rw [← List.ofFn_get v, List.map_ofFn, Fin.prod_ofFn]
      rfl
    exact (IsAlgClosed.splits D).eq_prod_roots.trans (by rw [hprod])
  have hn := congrArg (fun p : Poly => p.eval 0) hD
  simp [eval_prod, h0] at hn
  have hf : ∀ i, (X - C (a i)) = C (-a i) * (1 - C (a i)⁻¹ * X) := by
    intro i
    rw [mul_sub, mul_one, ← mul_assoc, ← map_mul, neg_mul, mul_inv_cancel₀ (hne i)]
    simp
    <;> ring
  conv_lhs => rw [hD]
  simp_rw [hf]
  rw [Finset.prod_mul_distrib, ← mul_assoc, ← map_prod, ← map_mul]
  have heq : D.leadingCoeff * ∏ i, -a i = 1 := by simpa using hn.symm
  rw [heq, map_one, one_mul]

lemma diskDivisorSimple (W D : Poly) (z : ℂ) (hz : ‖z‖ = 1) (hd : D.eval z ≠ 0)
    (h : ∀ t : ℂ, ‖t‖ ≤ 1 → (1-‖t‖)*‖D.eval t‖ ≤ ‖W.eval t‖) :
    ¬ (X - C z)^2 ∣ W := by
  rintro ⟨p,hp⟩
  have hf : Continuous (fun s : ℝ => (1-s)*‖p.eval (s*z)‖) := by fun_prop
  have hg : Continuous (fun s : ℝ => ‖D.eval (s*z)‖) := by fun_prop
  have hi : (fun s : ℝ => (1-s)*‖p.eval (s*z)‖) 1 <
      (fun s : ℝ => ‖D.eval (s*z)‖) 1 := by simpa using norm_pos_iff.mpr hd
  have he := (isOpen_lt hf hg).mem_nhds hi
  obtain ⟨s, hs, hs0, hs1⟩ : ∃ s : ℝ, (1-s)*‖p.eval (s*z)‖ < ‖D.eval (s*z)‖ ∧
      0 < s ∧ s < 1 := by
    apply Filter.Eventually.exists (f := nhdsWithin (1 : ℝ) (Set.Iio 1))
    filter_upwards [nhdsWithin_le_nhds he,
      nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num)),
      self_mem_nhdsWithin] with t h1 h2 h3
    exact ⟨h1,h2,h3⟩
  have ht : ‖(s : ℂ)*z‖ = s := by simp [hz, abs_of_pos hs0]
  have hn : ‖(s : ℂ)*z-z‖ = 1-s := by
    rw [← sub_one_mul, norm_mul, hz, mul_one, ← Complex.ofReal_one, ← Complex.ofReal_sub]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg (show s-1 < 0 by linarith)]
    <;> ring
  have hu := h (s*z) (by rw [ht]; exact hs1.le)
  rw [ht, hp, eval_mul, eval_pow, eval_sub, eval_X, eval_C, norm_mul, norm_pow, hn] at hu
  nlinarith [mul_lt_mul_of_pos_left hs (sub_pos.mpr hs1)]

end

section
open Polynomial
open scoped ComplexConjugate

lemma toralOfBounds (W D : Poly) (hw : W.coeff 0 = 1)
    (hz : ∀ z : ℂ, ‖z‖ ≤ 1 → D.eval z ≠ 0)
    (hi : ∀ z : ℂ, ‖z‖ ≤ 1 → (1-‖z‖)*‖D.eval z‖ ≤ ‖W.eval z‖)
    (ho : ∀ z : ℂ, 1 < ‖z‖ → W.eval z ≠ 0) : toral W := by
  obtain ⟨l,c,hc,he⟩ := factoredLinear W hw
  have heq : ∀ i, ‖(c i)⁻¹‖ = 1 := by
    intro i
    rcases lt_trichotomy ‖(c i)⁻¹‖ 1 with h|h|h
    · have h₁ := hi _ h.le
      rw [(hc i).2, norm_zero] at h₁
      exact False.elim ((mul_pos (sub_pos.mpr h) (norm_pos_iff.mpr (hz _ h.le))).not_ge h₁)
    · exact h
    · exact False.elim (ho _ h (hc i).2)
  refine ⟨l,c,?_,fun i => ?_,he⟩
  · intro i j hij
    by_contra hne
    apply diskDivisorSimple W D (c i)⁻¹ (heq i) (hz _ (heq i).le) hi
    let f : Fin l → Poly := fun k => 1 - C (c k)*X
    have hj : j ∈ Finset.univ.erase i := by simp [Ne.symm hne]
    have hf : f i = -C (c i) * (X - C (c i)⁻¹) := by
      dsimp [f]
      rw [neg_mul, mul_sub, ← map_mul, mul_inv_cancel₀ (hc i).1, map_one]
      ring
    have hfj : f j = f i := by simp [f, hij]
    refine ⟨(-C (c i))^2 * ∏ k ∈ (Finset.univ.erase i).erase j, f k, ?_⟩
    rw [he]
    change (∏ k, f k) = _
    rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ f hj, hfj, hf]
    ring
  · simpa using congrArg (fun t : ℝ => t⁻¹) (heq i)

lemma reflectBound {l : ℕ} (c : Fin l → ℂ) (hc : ∀ i, ‖c i‖ < 1) (F : ℕ)
    (D : Poly) (hD : D = ∏ i, (1 - C (c i) * X)) :
    let Q : Poly := X^(F+1) * ∏ i, (X - C (conj (c i)))
    (∀ z : ℂ, ‖z‖ ≤ 1 → ‖Q.eval z‖ ≤ ‖z‖ * ‖D.eval z‖) ∧
    (∀ z : ℂ, 1 < ‖z‖ → ‖D.eval z‖ < ‖Q.eval z‖) := by
  dsimp only
  rw [hD]
  constructor
  · intro z hz
    simp only [eval_mul, eval_pow, eval_X, eval_prod, eval_sub, eval_C, eval_one,
      norm_mul, norm_pow, Complex.norm_prod]
    refine mul_le_mul ?_ ?_ (by positivity) (norm_nonneg _)
    · rw [pow_succ]
      exact mul_le_of_le_one_left (norm_nonneg z) (pow_le_one₀ (norm_nonneg z) hz)
    · exact Finset.prod_le_prod (fun i _ => norm_nonneg _) (fun i _ => reflected_inside _ _ (hc i) hz)
  · intro z hz
    simp only [eval_mul, eval_pow, eval_X, eval_prod, eval_sub, eval_C, eval_one,
      norm_mul, norm_pow, Complex.norm_prod]
    have he := fun i => reflected_outside _ _ (hc i) hz
    have hp : 0 < ∏ i, ‖z - conj (c i)‖ :=
      Finset.prod_pos (fun i _ => (norm_nonneg _).trans_lt (he i))
    refine lt_of_le_of_lt (Finset.prod_le_prod (fun i _ => norm_nonneg _)
      (fun i _ => (he i).le)) ?_
    simpa only [one_mul] using mul_lt_mul_of_pos_right (one_lt_pow₀ hz (Nat.succ_ne_zero F)) hp

theorem toralWeight (D : Poly) (F : ℕ) (h0 : D.coeff 0 = 1)
    (hz : ∀ z : ℂ, ‖z‖ ≤ 1 → D.eval z ≠ 0) :
    ∃ W : Poly, toral W ∧ (∀ j ≤ F, W.coeff j = D.coeff j) ∧
      ∀ z : ℂ, ‖z‖ = 1 → ‖W.eval z‖ ≤ 2 * ‖D.eval z‖ := by
  obtain ⟨l,c,hc,he⟩ := factoredLinear D h0
  have hc' : ∀ i, ‖c i‖ < 1 := by
    intro i
    have h : 1 < ‖(c i)⁻¹‖ := by
      by_contra! h
      exact hz _ h (hc i).2
    simpa using inv_lt_one_of_one_lt₀ h
  let Q : Poly := X^(F+1) * ∏ i, (X - C (conj (c i)))
  have hb := reflectBound c hc' F D he
  have hf : ∀ j ≤ F, (D+Q).coeff j = D.coeff j := by
    intro j hj
    dsimp only [Q]
    rw [coeff_add, coeff_X_pow_mul', if_neg (by omega), add_zero]
  refine ⟨D+Q,toralOfBounds _ D ((hf 0 (by omega)).trans h0) hz ?_ ?_,hf,?_⟩
  · intro z h
    have hq : ‖Q.eval z‖ ≤ ‖z‖ * ‖D.eval z‖ := hb.1 z h
    have htri := norm_add_le (D.eval z + Q.eval z) (-(Q.eval z))
    simp only [add_neg_cancel_right,norm_neg] at htri
    rw [eval_add]
    linarith
  · intro z h hx
    rw [eval_add] at hx
    have hlt : ‖D.eval z‖ < ‖Q.eval z‖ := hb.2 z h
    have hm : D.eval z = -(Q.eval z) := eq_neg_of_add_eq_zero_left hx
    rw [hm, norm_neg] at hlt
    exact hlt.false
  · intro z h
    have hq : ‖Q.eval z‖ ≤ ‖z‖ * ‖D.eval z‖ := hb.1 z h.le
    rw [h, one_mul] at hq
    rw [eval_add]
    exact (norm_add_le _ _).trans (by linarith)

end

def windowBound (r n N F : ℕ) (D : Poly) : Prop :=
  ∃ L : ℝ, 0 ≤ L ∧ ∀ (p q : Poly) (a : ℕ) (M E : ℝ), 0 ≤ M → 0 ≤ E →
    boundedOnCircle p M → supportedOnCurve N q →
    (∀ j ≤ F, ‖p.coeff (a+j) - (D*q).coeff j‖ ≤ E) →
    (∑ i : Fin r, ‖p.coeff (a+sel n N i.val)‖) ≤ 3*M + L*E

section
open AddCircle
open scoped ComplexConjugate

def fm (w : UnitAddCircle → ℝ) (d : ℤ) :=
  ∫ t : UnitAddCircle, (w t : ℂ) * fourier d t ∂haarAddCircle

lemma fmUnit (d : ℤ) : fm (fun _ => 1) d = if d = 0 then 1 else 0 := by
  have h := congrFun (fourierCoeff_fourier (T := 1) d) 0
  simp only [fourierCoeff, neg_zero, fourier_zero, smul_eq_mul, one_mul] at h
  unfold fm
  simp only [Complex.ofReal_one, one_mul]
  rw [h]
  by_cases hd : d = 0
  · subst d
    simp
  · rw [Pi.single_eq_of_ne (Ne.symm hd), if_neg hd]

lemma circleInt {f : UnitAddCircle → ℂ} (h : Continuous f) :
    Integrable f haarAddCircle :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma fmStep (w : UnitAddCircle → ℝ) (hw : Continuous w) (c : ℂ) (b d : ℤ) :
    fm (fun t => w t * (1 + (c * fourier (-b) t).re)) d =
      fm w d + c/2 * fm w (d + -b) + conj c/2 * fm w (d+b) := by
  have h (t : UnitAddCircle) :
      ((w t * (1 + (c * fourier (-b) t).re) : ℝ) : ℂ) * fourier d t =
       (w t : ℂ) * fourier d t + c/2 * ((w t : ℂ) * fourier (d + -b) t) +
        conj c/2 * ((w t : ℂ) * fourier (d+b) t) := by
    have hc := Complex.add_conj (c * fourier (-b) t)
    rw [map_mul, fourier_neg, starRingEnd_self_apply] at hc
    rw [fourier_add, fourier_add, fourier_neg]
    push_cast at hc ⊢
    linear_combination -(w t : ℂ) * fourier d t / 2 * hc
  unfold fm
  simp_rw [h]
  rw [integral_add (circleInt (by fun_prop)) (circleInt (by fun_prop)),
    integral_add (circleInt (by fun_prop)) (circleInt (by fun_prop)),
    integral_const_mul, integral_const_mul]

lemma unitCharNorm (d : ℤ) (x : UnitAddCircle) : ‖fourier d x‖ = 1 := by
  rw [fourier_apply]
  exact Circle.norm_coe _

lemma rieszKernel (r : ℕ) (σ : ℕ → ℂ) (hσ : ∀ i, ‖σ i‖ ≤ 1) :
    ∃ w : UnitAddCircle → ℝ, Continuous w ∧ (∀ x, 0 ≤ w x) ∧ fm w 0 = 1 ∧
      (∀ d : ℤ, 4^r ≤ 3*d ∨ 4^r ≤ -(3*d) → fm w d = 0) ∧
      ∀ i < r, fm w (4^i) = σ i/2 := by
  induction r with
  | zero =>
    refine ⟨fun _ => 1, by fun_prop, fun _ => by norm_num, by simp [fmUnit], ?_, ?_⟩
    · intro d hd
      rw [pow_zero] at hd
      rw [fmUnit, if_neg (by omega)]
    · intro i hi
      omega
  | succ r ih =>
    obtain ⟨w,hw,hp,hm,hs,hi⟩ := ih
    have h4 : 0 < (4:ℤ)^r := by positivity
    refine ⟨fun t => w t * (1 + (σ r * fourier (-(4^r : ℤ)) t).re), by fun_prop,
      ?_, ?_, ?_, ?_⟩
    · intro t
      refine mul_nonneg (hp t) ?_
      have h := Complex.abs_re_le_norm (σ r * fourier (-(4^r : ℤ)) t)
      rw [norm_mul, unitCharNorm, mul_one] at h
      linarith [(abs_le.mp (h.trans (hσ r))).1]
    · rw [fmStep w hw, hm, hs (0 + -(4^r)) (by omega), hs (0 + 4^r) (by omega)]
      ring
    · intro d hd
      rw [pow_succ] at hd
      rw [fmStep w hw, hs d (by omega), hs (d + -(4^r)) (by omega), hs (d+4^r) (by omega)]
      ring
    · intro i hir
      rw [fmStep w hw]
      by_cases h : i = r
      · subst i
        rw [add_neg_cancel, hm, hs (4^r) (by omega), hs (4^r+4^r) (by omega)]
        ring
      · have h' : i < r := by omega
        have hi4 : (4:ℤ)^(i+1) ≤ 4^r := pow_le_pow_right₀ (by norm_num) h'
        have hpos : 0 < (4:ℤ)^i := by positivity
        rw [pow_succ] at hi4
        rw [hi i h', hs (4^i + -(4^r)) (by omega), hs (4^i+4^r) (by omega)]
        ring

lemma fmInt {w : UnitAddCircle → ℝ} (hm : fm w 0 = 1) :
    (∫ x, w x ∂haarAddCircle) = 1 := by
  unfold fm at hm
  simp only [fourier_zero, mul_one, integral_complex_ofReal] at hm
  exact Complex.ofReal_injective (hm.trans Complex.ofReal_one.symm)

lemma fmBound {w : UnitAddCircle → ℝ} (hw : Continuous w) (hp : ∀ x, 0 ≤ w x)
    (hm : fm w 0 = 1) (d : ℤ) : ‖fm w d‖ ≤ 1 := by
  refine (norm_integral_le_of_norm_le
    (hw.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (Filter.Eventually.of_forall fun t => ?_)).trans_eq (fmInt hm)
  rw [norm_mul, unitCharNorm, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hp t)]

lemma fmPowers (j : ℕ) (x : UnitAddCircle) : fourier (j : ℤ) x = fourier 1 x ^ j := by
  induction j with
  | zero => rw [Nat.cast_zero, fourier_zero, pow_zero]
  | succ j ih => rw [Nat.cast_succ, fourier_add, ih, pow_succ]

lemma fmPolynomial {w : UnitAddCircle → ℝ} (hw : Continuous w) (hp : ∀ x, 0 ≤ w x)
    (hm : fm w 0 = 1) (p : Poly) (a l : ℕ) (hl : p.natDegree < l)
    (M : ℝ) (hb : boundedOnCircle p M) :
    ‖∑ j ∈ Finset.range l, p.coeff j * fm w (j - (a : ℤ))‖ ≤ M := by
  have h (t : UnitAddCircle) :
      ∑ j ∈ Finset.range l, p.coeff j * ((w t : ℂ) * fourier (j - (a : ℤ)) t) =
      (w t : ℂ) * fourier (-(a : ℤ)) t * p.eval (fourier 1 t) := by
    rw [Polynomial.eval_eq_sum_range' hl, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [sub_eq_add_neg, fourier_add, fmPowers]
    ring
  unfold fm
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ (fun _ _ => circleInt (by fun_prop))]
  simp_rw [h]
  have hi : Integrable (fun t => M * w t) haarAddCircle :=
    (show Continuous (fun t => M * w t) by fun_prop).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  refine (norm_integral_le_of_norm_le hi (Filter.Eventually.of_forall fun t => ?_)).trans_eq ?_
  · rw [norm_mul, norm_mul, unitCharNorm, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (hp t), mul_comm M]
    exact mul_le_mul_of_nonneg_left (hb _ (unitCharNorm _ _)) (hp t)
  · rw [integral_const_mul, fmInt hm, mul_one]

lemma circleCoeff {p : Poly} {M : ℝ} (hb : boundedOnCircle p M) (a : ℕ) :
    ‖p.coeff a‖ ≤ M := by
  have h := fmPolynomial (w := fun _ => 1) (by fun_prop) (fun _ => by norm_num)
    (by simp [fmUnit]) p a (p.natDegree+a+1) (by omega) M hb
  simp only [fmUnit, sub_eq_zero, Nat.cast_inj, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_range, if_pos (show a < p.natDegree+a+1 by omega)] at h
  exact h

end

lemma offsetSum (f : ℕ → ℂ) (a b l : ℕ) (h : a + b < l)
    (hf : ∀ j < l, j < a ∨ a + b < j → f j = 0) :
    ∑ j ∈ Finset.range (b+1), f (a+j) = ∑ j ∈ Finset.range l, f j := by
  have ht : (Finset.range (b+1)).image (fun j => a+j) ⊆ Finset.range l := by
    intro k hk
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hk
    rw [Finset.mem_range] at hj ⊢
    omega
  have hi : Set.InjOn (fun j => a+j) ↑(Finset.range (b+1)) := by
    intro i _ j _ he
    dsimp at he
    omega
  refine (Finset.sum_image (f := f) hi).symm.trans (Finset.sum_subset ht ?_)
  intro j hj he
  apply hf j (Finset.mem_range.mp hj)
  by_contra! hh
  exact he (Finset.mem_image.mpr ⟨j-a,Finset.mem_range.mpr (by omega), by omega⟩)

lemma phaseChoices (g : ℕ → ℂ) :
    ∃ σ : ℕ → ℂ, (∀ i, ‖σ i‖ ≤ 1) ∧ ∀ i, g i * (σ i / 2) = (‖g i‖ : ℂ) / 2 := by
  refine ⟨fun i => (‖g i‖ : ℂ) / g i, ?_, ?_⟩
  · intro i
    by_cases h : g i = 0
    · simp [h]
    · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
        div_self (norm_pos_iff.mpr h).ne']
  · intro i
    by_cases h : g i = 0
    · simp [h]
    · rw [← mul_div_assoc, mul_div_cancel₀ _ h]

lemma pickCoeffs (r n : ℕ) (hn : n = 4^r) (g : ℕ → ℂ)
    (u : ℕ → ℂ) (hu : ∀ j, ‖u j‖ ≤ 1)
    (he : ∀ i < r, g (4^i) * u (4^i) = (‖g (4^i)‖ : ℂ) / 2) :
    (∑ i : Fin r, ‖g (4^i.val)‖) / 2 ≤ ‖∑ j ∈ Finset.range (n+1), g j * u j‖ +
      ∑ j ∈ (Finset.range (n+1)).filter (fun j => ∀ i : Fin r, j ≠ 4^i.val), ‖g j‖ := by
  let s := Finset.univ.image (fun i : Fin r => (4:ℕ)^i.val)
  have hs : s ⊆ Finset.range (n+1) := by
    intro b hb
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hb
    have := pow_lt_pow_right₀ (show 1 < (4:ℕ) by norm_num) i.isLt
    rw [Finset.mem_range]
    omega
  have hu' : Finset.range (n+1) \ s =
      (Finset.range (n+1)).filter (fun j => ∀ i : Fin r, j ≠ 4^i.val) := by
    ext b
    simp [s, eq_comm]
  let f := fun j => g j * u j
  have hv : ∑ j ∈ s, f j = (((∑ i : Fin r, ‖g (4^i.val)‖) / 2 : ℝ) : ℂ) := by
    unfold s
    rw [Finset.sum_image, Complex.ofReal_div, Complex.ofReal_sum, Finset.sum_div]
    · apply Finset.sum_congr rfl
      intro i _
      simpa only [Complex.ofReal_ofNat] using he i.val i.isLt
    · intro i _ k _ h
      exact Fin.ext ((pow_right_strictMono₀ (show 1 < (4:ℕ) by norm_num)).injective h)
  have h := Finset.sum_sdiff hs (f := f)
  rw [hu'] at h
  have hle : ‖∑ j ∈ s, f j‖ ≤ ‖∑ j ∈ Finset.range (n+1), f j‖ +
      ∑ j ∈ (Finset.range (n+1)).filter (fun j => ∀ i : Fin r, j ≠ 4^i.val), ‖g j‖ := by
    rw [← h]
    refine (norm_le_norm_sub_add _ ((∑ j ∈ (Finset.range (n+1)).filter
      (fun j => ∀ i : Fin r, j ≠ 4^i.val), f j) + ∑ j ∈ s, f j)).trans ?_
    rw [add_comm]
    refine add_le_add le_rfl ?_
    rw [norm_sub_rev, add_sub_cancel_right]
    refine (norm_sum_le _ _).trans ?_
    apply Finset.sum_le_sum
    intro j _
    exact (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (hu j))
  rw [hv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hle
  exact hle

lemma coeffSameLow (D q : Poly) (B j : ℕ) (hj : j ≤ B)
    (hD : ∀ k ≤ B, D.coeff k = if k = 0 then 1 else 0) :
    (D*q).coeff j = q.coeff j := by
  rw [Polynomial.coeff_mul, Finset.sum_eq_single_of_mem (0,j) (by simp)]
  · simp [hD 0 (by omega)]
  · rintro ⟨a,b⟩ hab hne
    simp at hab
    dsimp
    have ha : a ≠ 0 := by
      intro h
      apply hne
      subst a
      simp_all
    rw [hD a (by omega), if_neg ha, zero_mul]

lemma outsideRow (n N j : ℕ) (hN : N = 10*(n+1))
    (h : j < n*N ∨ n*N+n < j)
    (h' : 3*j < 3*(n*N)+n) (h'' : 3*(n*N) < 3*j+n)
    (x y : ℕ) (he : j = N*x+(N+1)*y) : False := by
  rcases lt_trichotomy (x+y) n with hl|hl|hl
  · have hm := Nat.mul_le_mul_left N (show x+y+1 ≤ n by omega)
    nlinarith
  · have hh : j = n*N+y := by rw [← hl]; nlinarith
    omega
  · have hm := Nat.mul_le_mul_left N (show n+1 ≤ x+y by omega)
    nlinarith

lemma moveWindow {r n N F : ℕ} (hn : n = 4^r) (hN : N = 10*(n+1))
    (hF : F = N*N-N-1) (D : Poly) (hg : gapEstimate r n N F D)
    (p q : Poly) (a : ℕ) (M E : ℝ) (hp : boundedOnCircle p M)
    (hq : supportedOnCurve N q)
    (he : ∀ j ≤ F, ‖p.coeff (a+j) - (D*q).coeff j‖ ≤ E)
    {w : UnitAddCircle → ℝ} (hw : Continuous w) (hw' : ∀ x, 0 ≤ w x)
    (hm : fm w 0 = 1)
    (hs : ∀ d : ℤ, 4^r ≤ 3*d ∨ 4^r ≤ -(3*d) → fm w d = 0) :
    ‖∑ b ∈ Finset.range (n+1), (D*q).coeff (n*N+b) * fm w b‖ ≤ M + (F+1:ℕ)*E := by
  let t (j : ℕ) := fm w ((j : ℤ) - ↑(n*N))
  have ht (j : ℕ) (h : 3*(n*N)+n ≤ 3*j ∨ 3*j+n ≤ 3*(n*N)) : t j = 0 := by
    apply hs
    have hn' : (4:ℤ)^r = n := by exact_mod_cast hn.symm
    omega
  have hmin : n ≤ n*N := by rw [hN]; nlinarith
  have hmax : n*N+n ≤ F := by
    have : n*N+n+1+N ≤ N*N := by rw [hN]; nlinarith
    omega
  have hrow : ∑ b ∈ Finset.range (n+1), (D*q).coeff (n*N+b) * fm w b =
      ∑ j ∈ Finset.range (F+1), (D*q).coeff j * t j := by
    refine Eq.trans ?_ (offsetSum (fun j => (D*q).coeff j * t j) (n*N) n (F+1) (by omega) ?_)
    · apply Finset.sum_congr rfl
      intro j _
      simp [t]
    · intro j hj h
      by_cases hu : 3*(n*N)+n ≤ 3*j ∨ 3*j+n ≤ 3*(n*N)
      · rw [ht j hu, mul_zero]
      rw [coeffSameLow D q _ _ (by nlinarith [show 3*j < 3*(n*N)+n by omega]) hg.1]
      have hjq : q.coeff j = 0 := by
        by_contra hne
        obtain ⟨x,y,hxy⟩ := hq _ hne
        exact outsideRow n N j hN h (by omega) (by omega) x y hxy
      rw [hjq, zero_mul]
  have hpoly : ‖∑ j ∈ Finset.range (F+1), p.coeff (a+j) * t j‖ ≤ M := by
    let l := p.natDegree+a+F+1
    have h := fmPolynomial hw hw' hm p (a+n*N) l (by unfold l; omega) M hp
    rw [← offsetSum _ a F l (by unfold l; omega) ?_] at h
    · simpa only [Nat.cast_add, add_sub_add_left_eq_sub, t] using h
    · intro j hj hu
      have hz : fm w ((j : ℤ) - ↑(a+n*N)) = 0 := by
        apply hs
        have hn' : (4:ℤ)^r = n := by exact_mod_cast hn.symm
        omega
      rw [hz, mul_zero]
  rw [hrow]
  refine (norm_le_norm_sub_add _ (∑ j ∈ Finset.range (F+1), p.coeff (a+j) * t j)).trans ?_
  rw [add_comm]
  refine add_le_add hpoly ?_
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ Finset.range (F+1), E := by
      apply Finset.sum_le_sum
      intro j hj
      rw [← sub_mul, norm_mul, norm_sub_rev]
      exact (mul_le_of_le_one_right (norm_nonneg _) (fmBound hw hw' hm _)).trans
        (he j (by rw [Finset.mem_range] at hj; omega))
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

theorem rieszWindow (r n N F : ℕ) (hr : 0 < r)
    (hn : n = 4^r) (hN : N = 10*(n+1)) (hF : F = N*N-N-1)
    (D : Poly) (hg : gapEstimate r n N F D) : windowBound r n N F D := by
  refine ⟨2*((F+1:ℕ) : ℝ)+1+r, by positivity, ?_⟩
  intro p q a M E hM hE hp hq he
  let g := fun b => (D*q).coeff (n*N+b)
  obtain ⟨σ,hσ,hc⟩ := phaseChoices (fun i => g (4^i))
  obtain ⟨w,hw,hw',hm,hs,hi⟩ := rieszKernel r σ hσ
  have hgap := hg.2 q hq (M+E) (by positivity) (by
    intro j hj
    have h := norm_sub_norm_le ((D*q).coeff j) (p.coeff (a+j))
    rw [norm_sub_rev] at h
    linarith [he j hj, circleCoeff hp (a+j)])
  have h1 := pickCoeffs r n hn g (fun j => fm w j) (fun j => fmBound hw hw' hm j)
    (by
      intro i hir
      rw [Nat.cast_pow, Nat.cast_ofNat, hi i hir]
      exact hc i)
  have h2 := moveWindow hn hN hF D hg p q a M E hp hq he hw hw' hm hs
  have h3 : (∑ i : Fin r, ‖p.coeff (a+sel n N i.val)‖) ≤
      (∑ i : Fin r, ‖g (4^i.val)‖) + r*E := by
    calc
      _ ≤ ∑ i : Fin r, (‖g (4^i.val)‖ + E) := by
        apply Finset.sum_le_sum
        intro i _
        have hj : sel n N i.val ≤ F := by
          unfold sel
          have : n*N+n+1+N ≤ N*N := by rw [hN]; nlinarith
          have := pow_lt_pow_right₀ (show 1 < (4:ℕ) by norm_num) i.isLt
          omega
        refine (norm_le_norm_sub_add _ (g (4^i.val))).trans ?_
        rw [add_comm]
        exact add_le_add le_rfl (he _ hj)
      _ = _ := by simp [Finset.sum_add_distrib]
  unfold g at h1 h3
  linarith only [h1, h2, h3, hgap, hE, hM]

def rms (μ : Measure Pair) (f : Ambient) (c : ℂ) : ℝ :=
  Real.sqrt (∫ x, ‖f x - c‖ ^ 2 ∂μ)

def representsZero (μ : Measure Pair) : Prop :=
  IsProbabilityMeasure μ ∧ ∀ p : ℕ × ℕ, p ≠ (0,0) → (∫ x, monomial p x ∂μ) = 0

def weakTest (r : ℕ) (S : Submodule ℂ Ambient) (adjust : Prop) : Prop :=
  ∃ (μ : Measure Pair) (V : Ambient →ₗ[ℂ] (Fin r → ℂ)) (y : Fin r → Ambient) (L : ℝ),
    representsZero μ ∧ 0 ≤ L ∧
    (∀ f ∈ AP, ∀ c : ℂ, (adjust ∨ c = 0) →
      ∑ i, ‖V f i‖ ≤ 3 * ‖f‖ + L * rms μ f c) ∧
    (∀ i, y i ∈ S ∧ ‖y i‖ ≤ 5 ∧ (∀ᵐ x ∂μ, y i x = 0)) ∧
    ∀ i j, V (y j) i = if i = j then 1 else 0

section
open scoped ENNReal
variable {ι : Type} [Fintype ι] {Z : Type} [MeasurableSpace Z]

def mixture (μ : Measure Z) (φ : ι → Z → Pair) : Measure Pair :=
  (Fintype.card ι : ℝ≥0∞)⁻¹ • ∑ i, μ.map (φ i)

lemma mixture_prob [Nonempty ι] (μ : Measure Z) [IsProbabilityMeasure μ]
    (φ : ι → Z → Pair) (hm : ∀ i, Measurable (φ i)) :
    IsProbabilityMeasure (mixture μ φ) := by
  constructor
  rw [mixture, Measure.smul_apply, smul_eq_mul, Measure.finsetSum_apply]
  have hu (i : ι) : μ.map (φ i) Set.univ = 1 := by
    rw [Measure.map_apply (hm i) MeasurableSet.univ, Set.preimage_univ, measure_univ]
  simp only [hu, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  exact ENNReal.inv_mul_cancel (by positivity) (by finiteness)

lemma mixture_ae (μ : Measure Z) (φ : ι → Z → Pair) (hm : ∀ i, Measurable (φ i))
    (g : Ambient) (hg : ∀ i, ∀ᵐ x ∂μ, g (φ i x) = 0) :
    ∀ᵐ x ∂mixture μ φ, g x = 0 := by
  rw [mixture, ← Measure.sum_fintype]
  refine Measure.ae_smul_measure (Measure.ae_sum_iff.mpr ?_) _
  intro i
  exact (ae_map_iff (hm i).aemeasurable
    (isClosed_eq g.continuous continuous_const).measurableSet).mpr (hg i)

variable {E : Type} [NormedAddCommGroup E]

lemma mix_int (μ : Measure Z) [IsProbabilityMeasure μ] (φ : Z → Pair) (hm : Measurable φ)
    {f : Pair → E} (hf : Continuous f) : Integrable (fun x => f (φ x)) μ := by
  let := Measure.isProbabilityMeasure_map (μ := μ) hm.aemeasurable
  exact (integrable_map_measure hf.aestronglyMeasurable hm.aemeasurable).mp
    (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

lemma mixture_integral [NormedSpace ℝ E] [CompleteSpace E] (μ : Measure Z) [IsProbabilityMeasure μ]
    (φ : ι → Z → Pair) (hm : ∀ i, Measurable (φ i)) {f : Pair → E} (hf : Continuous f) :
    (∫ y, f y ∂mixture μ φ) =
      (Fintype.card ι : ℝ)⁻¹ • ∫ x, ∑ i, f (φ i x) ∂μ := by
  have hi (i : ι) (_ : i ∈ Finset.univ) : Integrable f (μ.map (φ i)) := by
    let := Measure.isProbabilityMeasure_map (μ := μ) (hm i).aemeasurable
    exact hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [mixture, integral_smul_measure, integral_finsetSum_measure hi, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, integral_finsetSum _ (fun i _ => mix_int μ (φ i) (hm i) hf)]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact integral_map (hm i).aemeasurable hf.aestronglyMeasurable

end

section
open Polynomial

def fan (N m : ℕ) (V : ℕ → Poly) (c : ℂ) : Poly :=
  ∑ d ∈ Finset.range m, (X : Poly)^(N*d) * (V d).comp (C c * X)

def fanEntry (N j : ℕ) (V : ℕ → Poly) (d : ℕ) : Poly :=
  if N*d ≤ j then Polynomial.monomial ((j-N*d)/N) ((V d).coeff (j-N*d)) else 0

def fanRow (N m j : ℕ) (V : ℕ → Poly) : Poly :=
  ∑ d ∈ Finset.range m, fanEntry N j V d

lemma fan_row (N m j : ℕ) (V : ℕ → Poly) (c : ℂ) :
    (fan N m V c).coeff j = c^(j%N) * (fanRow N m j V).eval (c^N) := by
  rw [fan, finsetSum_coeff, fanRow, eval_finsetSum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  rw [coeff_X_pow_mul', fanEntry]
  split
  · rename_i h
    have hmod : (j-N*d)%N = j%N := by
      conv_rhs => rw [← Nat.sub_add_cancel h, Nat.add_mul_mod_self_left]
    have he := Nat.mod_add_div (j-N*d) N
    rw [hmod] at he
    rw [comp_C_mul_X_coeff, eval_monomial, ← pow_mul, mul_left_comm, ← pow_add, he]
  · rw [eval_zero, mul_zero]

def offset (N k : ℕ) := N*(N+1)*k

lemma shifted_weight (N d j k : ℕ) (hd : N*d ≤ j) (hu : j-N*d ≤ d)
    (hk : k ≤ (j-N*d)/N) : ∃ a b : ℕ, j = offset N k + (N*a+(N+1)*b) := by
  have hn : N*k ≤ j-N*d := by
    have := Nat.mul_le_mul_left N hk
    have := Nat.mod_add_div (j-N*d) N
    omega
  refine ⟨d-(j-N*d),j-N*d-N*k,?_⟩
  have ha := congrArg (fun u : ℕ => N*u) (Nat.sub_add_cancel hu)
  have hb := congrArg (fun u : ℕ => (N+1)*u) (Nat.sub_add_cancel hn)
  unfold offset
  nlinarith only [ha,hb,Nat.sub_add_cancel hd]

lemma fan_deg (N m j k : ℕ) (V : ℕ → Poly) (hv : ∀ d < m, (V d).natDegree ≤ d)
    (hj : ¬ ∃ a b : ℕ, j = offset N k + (N*a+(N+1)*b)) :
    (fanRow N m j V).natDegree ≤ k-1 := by
  apply natDegree_sum_le_of_forall_le
  intro d hd
  rw [fanEntry]
  split
  · rename_i h
    by_cases hu : j-N*d ≤ d
    · have hh : ¬ k ≤ (j-N*d)/N := fun hk => hj (shifted_weight N d j k h hu hk)
      exact (natDegree_monomial_le _).trans (by omega)
    · rw [coeff_eq_zero_of_natDegree_lt ((hv d (Finset.mem_range.mp hd)).trans_lt
        (lt_of_not_ge hu)), map_zero, natDegree_zero]
      omega
  · rw [natDegree_zero]; omega

lemma fan_support (N m j k : ℕ) (hk : 0 < k) (V : ℕ → Poly) (hv : ∀ d < m, (V d).natDegree ≤ d)
    (c : Fin k → ℂ) (hc : ∀ i, c i ≠ 0) (hi : Function.Injective (fun i => c i ^ N))
    (hz : ∀ i, (fan N m V (c i)).coeff j = 0) (hj : (fan N m V 1).coeff j ≠ 0) :
    ∃ a b : ℕ, j = offset N k + (N*a+(N+1)*b) := by
  by_contra h
  have he (i : Fin k) : (fanRow N m j V).eval (c i ^ N) = 0 := by
    have hh := hz i
    rw [fan_row] at hh
    exact (mul_eq_zero.mp hh).resolve_left (pow_ne_zero _ (hc i))
  have hzero := eq_zero_of_natDegree_lt_card_of_eval_eq_zero (fanRow N m j V) hi he
    (by rw [Fintype.card_fin]; have := fan_deg N m j k V hv h; omega)
  apply hj
  rw [fan_row, hzero, eval_zero, mul_zero]

lemma fan_factor (N m F k : ℕ) (hk : 0 < k) (V : ℕ → Poly) (hv : ∀ d < m, (V d).natDegree ≤ d)
    (c : Fin k → ℂ) (hc : ∀ i, c i ≠ 0) (hi : Function.Injective (fun i => c i ^ N))
    (hz : ∀ i, ∀ j ≤ offset N k + F, (fan N m V (c i)).coeff j = 0)
    (hN : 2 ≤ N) (hF : F = N*N-N-1) :
    ∃ q : Poly, supportedOnCurve N q ∧ fan N m V 1 = X^(offset N k) * q := by
  have h (j : ℕ) (hj : j ≤ offset N k + F) :=
    fan_support N m j k hk V hv c hc hi (fun i => hz i j hj)
  have hd : X^(offset N k) ∣ fan N m V 1 := by
    apply X_pow_dvd_iff.mpr
    intro j hj
    by_contra hn
    obtain ⟨a,b,he⟩ := h j (by omega) hn
    omega
  obtain ⟨q,hq⟩ := hd
  refine ⟨q,?_,hq⟩
  intro j hj
  by_cases hle : j ≤ F
  · have hh : (fan N m V 1).coeff (j+offset N k) ≠ 0 := by
      rw [hq, coeff_X_pow_mul]
      exact hj
    obtain ⟨a,b,he⟩ := h (j+offset N k) (by omega) hh
    exact ⟨a,b,by omega⟩
  · exact inCone_tail N j hN (by omega)

end

section
open Polynomial

lemma toral_parameters {W : Poly} (ht : toral W) :
    W ≠ 0 ∧ W.coeff 0 = 1 ∧ ∃ (l : ℕ) (z : Fin l → ℂ), W.natDegree = l ∧
    Function.Injective z ∧ (∀ i, ‖z i‖ = 1) ∧ (∀ i, W.eval (z i) = 0) ∧
    W = ∏ i, (1 - C (z i)⁻¹ * X) := by
  obtain ⟨l,u,hi,hu,rfl⟩ := ht
  have hn (i : Fin l) : u i ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; norm_num)
  have h0 (i : Fin l) : (1 - C (u i)*X : Poly) ≠ 0 := by
    intro h
    have hh := congrArg (eval (0:ℂ)) h
    simp at hh
  refine ⟨Finset.prod_ne_zero_iff.mpr (fun i _ => h0 i),?_,l,fun i => (u i)⁻¹,?_,?_,?_,?_,?_⟩
  · rw [coeff_zero_eq_eval_zero]
    simp [eval_prod]
  · rw [natDegree_prod _ _ (fun i _ => h0 i)]
    have hd (i : Fin l) : (1 - C (u i)*X : Poly).natDegree = 1 := by
      rw [natDegree_sub_eq_right_of_natDegree_lt, natDegree_C_mul_X _ (hn i)]
      rw [natDegree_one, natDegree_C_mul_X _ (hn i)]
      omega
    simp [hd]
  · exact fun i j h => hi (inv_injective h)
  · intro i
    rw [norm_inv,hu,inv_one]
  · intro i
    rw [eval_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [eval_sub, eval_one, eval_mul, eval_C, eval_X, mul_inv_cancel₀ (hn i),sub_self]
  · simp

lemma poly_divide {l : ℕ} {z : Fin l → ℂ} {W : Poly} (hw : W ≠ 0)
    (hd : W.natDegree = l) (hi : Function.Injective z) (hz : ∀ i, W.eval (z i) = 0)
    (U : Poly) (hu : ∀ i, U.eval (z i) = 0) : U = W * (U / W) := by
  have hm : U % W = 0 := by
    by_contra h
    have ht := (natDegree_lt_natDegree_iff h).mpr (degree_mod_lt U hw)
    rw [hd] at ht
    apply h
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hi _ (by simpa using ht)
    intro i
    have he := congrArg (eval (z i)) (EuclideanDomain.mod_add_div U W)
    rwa [eval_add, eval_mul, hz, zero_mul, add_zero, hu] at he
  simpa only [hm,zero_add] using (EuclideanDomain.mod_add_div U W).symm

lemma fan_divide {l : ℕ} {z : Fin l → ℂ} {W : Poly} (hw : W ≠ 0)
    (hd : W.natDegree = l) (hi : Function.Injective z) (hz : ∀ i, W.eval (z i) = 0)
    (N m : ℕ) (U : ℕ → Poly) (hu : ∀ d < l+m, (U d).natDegree ≤ d)
    (he : ∀ d < l+m, ∀ i, (U d).eval (z i) = 0) :
    ∃ V : ℕ → Poly, (∀ d < m, (V d).natDegree ≤ d) ∧
      ∀ c : ℂ, fan N (l+m) U c = X^(N*l) * (W.comp (C c * X) * fan N m V c) := by
  let V (d : ℕ) := U (l+d) / W
  have hh (d : ℕ) (h : d < m) : U (l+d) = W * V d :=
    poly_divide hw hd hi hz _ (he _ (by omega))
  refine ⟨V,?_,?_⟩
  · intro d h
    by_cases hv : V d = 0
    · rw [hv,natDegree_zero]; omega
    have h' := hu (l+d) (by omega)
    rw [hh d h, natDegree_mul hw hv, hd] at h'
    omega
  intro c
  rw [fan, Finset.sum_range_add, Finset.sum_eq_zero (s := Finset.range l), zero_add,
    fan, Finset.mul_sum, Finset.mul_sum]
  · apply Finset.sum_congr rfl
    intro d h
    rw [hh d (Finset.mem_range.mp h), mul_comp, mul_add, pow_add]
    ring
  · intro d hd'
    have h := Finset.mem_range.mp hd'
    have h0 := eq_zero_of_natDegree_lt_card_of_eval_eq_zero (U d) hi
      (he d (by omega)) (by rw [Fintype.card_fin]; exact (hu d (by omega)).trans_lt h)
    rw [h0,zero_comp,mul_zero]

end

section
open Polynomial

lemma jet_cancel (U W : Poly) (a M : ℕ) (hw : W.coeff 0 = 1)
    (h : ∀ j ≤ a+M, (X^a * (W * U)).coeff j = 0) :
    ∀ j ≤ M, U.coeff j = 0 := by
  have hd : X^(M+1) ∣ W * U := by
    apply X_pow_dvd_iff.mpr
    intro j hj
    simpa only [coeff_X_pow_mul] using h (j+a) (by omega)
  have ht : ¬ X ∣ W := by rw [X_dvd_iff,hw]; norm_num
  exact fun j hj => X_pow_dvd_iff.mp (prime_X.pow_dvd_of_dvd_mul_left _ ht hd) j (by omega)

lemma curve_kernel {l : ℕ} {z : Fin l → ℂ} {W : Poly} (hw : W ≠ 0) (hw' : W.coeff 0 = 1)
    (hd : W.natDegree = l) (hi : Function.Injective z) (hz : ∀ i, W.eval (z i) = 0)
    (N m F k : ℕ) (hk : 0 < k) (hN : 2 ≤ N) (hF : F = N*N-N-1)
    (c : Fin k → ℂ) (hc : ∀ i, c i ≠ 0) (hinj : Function.Injective (fun i => c i ^ N))
    (U : ℕ → Poly) (hu : ∀ d < l+m, (U d).natDegree ≤ d)
    (he : ∀ d < l+m, ∀ i, (U d).eval (z i) = 0)
    (h : ∀ i, ∀ j ≤ N*l + (offset N k + F), (fan N (l+m) U (c i)).coeff j = 0) :
    ∃ q : Poly, supportedOnCurve N q ∧ fan N (l+m) U 1 = X^(N*l+offset N k) * (W*q) := by
  obtain ⟨V,hv,hv'⟩ := fan_divide hw hd hi hz N m U hu he
  have hh (i : Fin k) : ∀ j ≤ offset N k+F, (fan N m V (c i)).coeff j = 0 := by
    refine jet_cancel _ (W.comp (C (c i) * X)) (N*l) _ ?_ ?_
    · rw [comp_C_mul_X_coeff, hw', pow_zero, mul_one]
    · rw [← hv']
      exact h i
  obtain ⟨q,hq,eq⟩ := fan_factor N m F k hk V hv c hc hinj hh hN hF
  refine ⟨q,hq,?_⟩
  rw [hv',eq,map_one,one_mul,comp_X,pow_add]
  ring

end

lemma correct_coeff {E ι κ : Type} [AddCommGroup E] [Module ℂ E] [Fintype ι] [Fintype κ]
    (L : E →ₗ[ℂ] (ι → ℂ)) (P : E →ₗ[ℂ] (κ → ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : E, ∀ B : ℝ, 0 ≤ B → (∀ i, ‖L f i‖ ≤ B) →
      ∃ g : E, L g = 0 ∧ ∀ j, ‖P f j - P g j‖ ≤ C * B := by
  obtain ⟨R,hR⟩ := L.rangeRestrict.exists_rightInverse_of_surjective L.range_rangeRestrict
  let D := LinearMap.toContinuousLinearMap (P.comp R)
  refine ⟨‖D‖,D.opNorm_nonneg,?_⟩
  intro f B hB h
  let u := L.rangeRestrict f
  have hu : ‖u‖ ≤ B := (pi_norm_le_iff_of_nonneg hB).mpr h
  have he : L (R u) = L f :=
    congrArg Subtype.val (show L.rangeRestrict (R u) = u from
      DFunLike.congr_fun hR u)
  refine ⟨f-R u,by rw [map_sub, he, sub_self],?_⟩
  intro j
  rw [map_sub, Pi.sub_apply, sub_sub_cancel]
  exact (norm_le_pi_norm (D u) j).trans ((D.le_opNorm u).trans
    (mul_le_mul_of_nonneg_left hu D.opNorm_nonneg))

section
open AddCircle

def along (a b : ℕ) (u : UnitAddCircle) : C(UnitAddCircle,Pair) :=
  ⟨fun t => (a • t,u + b • t), by fun_prop⟩

lemma along_value (a b : ℕ) (u t : UnitAddCircle) :
    fourier 1 (along a b u t).1 = fourier 1 t ^ a ∧
    fourier 1 (along a b u t).2 = fourier 1 u * fourier 1 t ^ b := by
  have hh (k : ℕ) : fourier 1 (k • t) = fourier 1 t ^ k := by
    rw [← fmPowers,fourier_apply,one_zsmul,fourier_apply,natCast_zsmul]
  change fourier 1 (a • t) = _ ∧ fourier 1 (u + b • t) = _
  refine ⟨hh a,?_⟩
  rw [← hh b, fourier_one, fourier_one, fourier_one, toCircle_add, Circle.coe_mul]

lemma along_mono (a b : ℕ) (u t : UnitAddCircle) (p : ℕ × ℕ) :
    monomial p (along a b u t) = fourier 1 u ^ p.2 * fourier 1 t ^ (a*p.1+b*p.2) := by
  change fourier (p.1 : ℤ) (along a b u t).1 * fourier (p.2 : ℤ) (along a b u t).2 = _
  rw [fmPowers, fmPowers, (along_value a b u t).1, (along_value a b u t).2, mul_pow,
    pow_add, pow_mul, pow_mul]
  ring

def readAt (γ : C(UnitAddCircle,Pair)) (j : ℕ) : Ambient →ₗ[ℂ] ℂ where
  toFun f := ∫ t, fourier (-(j : ℤ)) t * f (γ t) ∂haarAddCircle
  map_add' := by
    intro f g
    simp only [ContinuousMap.add_apply, mul_add]
    exact integral_add (circleInt (by fun_prop)) (circleInt (by fun_prop))
  map_smul' := by
    intro a f
    simp only [ContinuousMap.smul_apply, RingHom.id_apply, smul_eq_mul]
    simp_rw [mul_left_comm _ a]
    exact integral_const_mul _ _

lemma read_poly (γ : C(UnitAddCircle,Pair)) (j : ℕ) (f : Ambient) (P : Poly)
    (h : ∀ t, f (γ t) = P.eval (fourier 1 t)) : readAt γ j f = P.coeff j := by
  let m := P.natDegree+j+1
  have he (t : UnitAddCircle) :
      fourier (-(j : ℤ)) t * f (γ t) =
      ∑ k ∈ Finset.range m, P.coeff k * ((1 : ℂ)*fourier (k-(j : ℤ)) t) := by
    rw [h, Polynomial.eval_eq_sum_range' (show P.natDegree < m by unfold m; omega), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [sub_eq_add_neg, fourier_add, fmPowers]
    ring
  change (∫ t, fourier (-(j : ℤ)) t * f (γ t) ∂haarAddCircle) = _
  simp_rw [he]
  rw [integral_finsetSum _ (fun _ _ => circleInt (by fun_prop))]
  simp_rw [integral_const_mul]
  have hh (d : ℤ) : (∫ t : UnitAddCircle, fourier d t ∂haarAddCircle) =
      if d = 0 then 1 else 0 := by simpa [fm] using fmUnit d
  simp only [hh, sub_eq_zero, Nat.cast_inj, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_range, if_pos (show j < m by unfold m; omega)]

end

section
open Polynomial

lemma along_ap (a b : ℕ) (u : UnitAddCircle) (f : Ambient) (hf : f ∈ AP) :
    ∃ P : Poly, ∀ t, f (along a b u t) = P.eval (fourier 1 t) := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨p,rfl⟩ := hf
    refine ⟨Polynomial.monomial (a*p.1+b*p.2) (fourier 1 u ^ p.2),?_⟩
    intro t
    rw [along_mono,eval_monomial]
  | zero => exact ⟨0,fun _ => (eval_zero).symm⟩
  | add f g _ _ ih ik =>
    obtain ⟨p,hp⟩ := ih
    obtain ⟨q,hq⟩ := ik
    exact ⟨p+q,fun t => by rw [ContinuousMap.add_apply, hp, hq, eval_add]⟩
  | smul a f _ ih =>
    obtain ⟨p,hp⟩ := ih
    exact ⟨a • p,fun t => by rw [ContinuousMap.smul_apply, hp, eval_smul]⟩

lemma read_mono (a b : ℕ) (u : UnitAddCircle) (p : ℕ × ℕ) (j : ℕ) :
    readAt (along a b u) j (OMA.S_mo_258717.monomial p) =
      if a*p.1+b*p.2 = j then fourier 1 u ^ p.2 else 0 := by
  rw [read_poly _ _ _ (Polynomial.monomial (a*p.1+b*p.2) (fourier 1 u ^ p.2))
    (fun t => by rw [along_mono, eval_monomial]),coeff_monomial]

def rowMono (p : ℕ × ℕ) (d : ℕ) : Poly :=
  if d = p.1+p.2 then Polynomial.monomial p.2 1 else 0

lemma row_fan (p : ℕ × ℕ) (c : ℂ) (N m : ℕ) :
    fan N m (rowMono p) c = if p.1+p.2 < m then
      Polynomial.monomial (N*p.1+(N+1)*p.2) (c^p.2) else 0 := by
  unfold fan
  have he (d : ℕ) (h : d ≠ p.1+p.2) : X^(N*d) * (rowMono p d).comp (C c * X) = 0 := by
    rw [rowMono,if_neg h,zero_comp,mul_zero]
  split
  · rename_i h
    rw [Finset.sum_eq_single_of_mem _ (Finset.mem_range.mpr h) (fun d _ hd => he d hd)]
    rw [rowMono,if_pos rfl,monomial_comp,map_one,one_mul,mul_pow,
      ← C_mul_X_pow_eq_monomial,← map_pow,show N*p.1+(N+1)*p.2 = N*(p.1+p.2)+p.2 by ring,pow_add]
    ring
  · rename_i h
    exact Finset.sum_eq_zero fun d hd => he d (by rintro rfl; exact h (Finset.mem_range.mp hd))

def hasRows (N m : ℕ) (f : Ambient) (U : ℕ → Poly) : Prop :=
  (∀ d < m, (U d).natDegree ≤ d) ∧
  (∀ d < m, ∀ u, readAt (along 1 1 u) d f = (U d).eval (fourier 1 u)) ∧
  (∀ j < m, ∀ u, readAt (along N (N+1) u) j f = (fan N m U (fourier 1 u)).coeff j)

lemma row_base (N m : ℕ) (hN : 0 < N) (p : ℕ × ℕ) :
    hasRows N m (OMA.S_mo_258717.monomial p) (rowMono p) := by
  refine ⟨?_,?_,?_⟩
  · intro d hd
    rw [rowMono]
    split
    · exact (natDegree_monomial_le _).trans (by omega)
    · simp
  · intro d hd u
    rw [read_mono,one_mul,one_mul,rowMono]
    by_cases h : d = p.1+p.2
    · rw [if_pos h, if_pos h.symm,eval_monomial,one_mul]
    · rw [if_neg h, if_neg (Ne.symm h),eval_zero]
  · intro j hj u
    rw [read_mono,row_fan]
    by_cases h : p.1+p.2 < m
    · rw [if_pos h,coeff_monomial]
    · have hn : N*p.1+(N+1)*p.2 ≠ j := by nlinarith [Nat.mul_le_mul_right (p.1+p.2) hN]
      rw [if_neg h,coeff_zero,if_neg hn]

lemma row_rep (N m : ℕ) (hN : 0 < N) (f : Ambient) (hf : f ∈ AP) :
    ∃ U, hasRows N m f U := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨p,rfl⟩ := hf
    exact ⟨_,row_base N m hN p⟩
  | zero =>
    refine ⟨fun _ => 0,by simp,by simp,?_⟩
    intro j _ u
    simp [fan]
  | add f g _ _ ih ik =>
    obtain ⟨P,hp,he,ha⟩ := ih
    obtain ⟨Q,hq,hf,hb⟩ := ik
    refine ⟨fun d => P d + Q d,fun d h => (natDegree_add_le _ _).trans
      (max_le (hp d h) (hq d h)),?_,?_⟩
    · intro d h u
      rw [map_add,he d h,hf d h,eval_add]
    · intro j h u
      rw [map_add,ha j h,hb j h]
      simp only [fan,add_comp,mul_add,Finset.sum_add_distrib,coeff_add]
  | smul a f _ ih =>
    obtain ⟨P,hp,he,ha⟩ := ih
    refine ⟨fun d => a • P d,fun d h => (natDegree_smul_le _ _).trans (hp d h),?_,?_⟩
    · intro d h u
      rw [map_smul,he d h,eval_smul]
    · intro j h u
      rw [map_smul,ha j h]
      simp only [fan,smul_comp,mul_smul_comm,← Finset.smul_sum,coeff_smul]

end

section
open AddCircle

lemma mean_square {Z : Type} [MeasurableSpace Z] (μ : Measure Z) [IsProbabilityMeasure μ]
    (g : Z → ℝ) (hi : Integrable g μ) (hs : Integrable (fun x => g x ^ 2) μ) :
    (∫ x, g x ∂μ)^2 ≤ ∫ x, g x ^ 2 ∂μ := by
  let a := ∫ x, g x ∂μ
  have h : 0 ≤ ∫ x, (g x ^ 2 - (2*a)*g x) + a^2 ∂μ := by
    apply integral_nonneg
    intro x
    change 0 ≤ g x ^ 2 - 2*a*g x + a^2
    nlinarith [sq_nonneg (g x - a)]
  have ht : Integrable (fun x => g x ^ 2 - (2*a)*g x) μ := hs.sub (hi.const_mul _)
  rw [integral_add ht (integrable_const _),
    integral_sub hs (hi.const_mul _), integral_const_mul] at h
  simp only [integral_const,probReal_univ,one_smul] at h
  dsimp only [a] at h
  linarith

variable {ι : Type} [Fintype ι]

def lawOf (γ : ι → C(UnitAddCircle,Pair)) :=
  mixture haarAddCircle (fun i => (γ i : UnitAddCircle → Pair))

lemma read_bound (γ : ι → C(UnitAddCircle,Pair)) (i : ι) (j : ℕ) (f : Ambient) :
    ‖readAt (γ i) j f‖ ≤ Real.sqrt (Fintype.card ι) * rms (lawOf γ) f 0 := by
  let : Nonempty ι := ⟨i⟩
  let g (i : ι) (t : UnitAddCircle) := ‖f (γ i t)‖
  have hg (k : ι) : Continuous (g k) := by unfold g; fun_prop
  have hi (k : ι) : Integrable (g k) haarAddCircle :=
    (hg k).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hs (k : ι) : Integrable (fun t => g k t ^ 2) haarAddCircle :=
    ((hg k).pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hb : ‖readAt (γ i) j f‖ ≤ ∫ t, g i t ∂haarAddCircle := by
    change ‖∫ t, fourier (-(j : ℤ)) t * f (γ i t) ∂haarAddCircle‖ ≤ _
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    simp only [norm_mul,unitCharNorm,one_mul,g]
  rw [rms, ← Real.sqrt_mul (by positivity)]
  apply Real.le_sqrt_of_sq_le
  refine (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans
    ((mean_square _ _ (hi i) (hs i)).trans ?_)
  simp only [sub_zero]
  rw [lawOf, mixture_integral _ _ (fun k => (γ k).continuous.measurable) (by fun_prop),
    smul_eq_mul, mul_inv_cancel_left₀ (by positivity)]
  change _ ≤ ∫ t, ∑ k, g k t ^ 2 ∂haarAddCircle
  rw [integral_finsetSum _ (fun k _ => hs k)]
  exact Finset.single_le_sum (f := fun k => ∫ t, g k t ^ 2 ∂haarAddCircle)
    (fun k _ => integral_nonneg (fun t => sq_nonneg (g k t)))
    (Finset.mem_univ i)

end

section
open AddCircle

lemma unit_param (w : ℂ) (hw : ‖w‖ = 1) : ∃ t : UnitAddCircle, fourier 1 t = w := by
  have hm : w ∈ Metric.sphere (0 : ℂ) 1 := by simpa using hw
  obtain ⟨t,ht⟩ := (homeomorphCircle (by norm_num : (1 : ℝ) ≠ 0)).surjective ⟨w,hm⟩
  rw [homeomorphCircle_apply] at ht
  exact ⟨t,by rw [fourier_one,ht]⟩

def tracePath (N : ℕ) := along N (N+1) 0

variable {l k : ℕ}

def listed (N : ℕ) (z : Fin l → UnitAddCircle) (u : Fin k → UnitAddCircle) :
    Fin l ⊕ Fin k → C(UnitAddCircle,Pair) :=
  Sum.elim (fun i => along 1 1 (z i)) (fun i => along N (N+1) (u i))

lemma path_zero (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (u : UnitAddCircle) (p : ℕ × ℕ) (hp : p ≠ (0,0)) :
    (∫ t, OMA.S_mo_258717.monomial p (along a b u t) ∂haarAddCircle) = 0 := by
  have hn : a*p.1+b*p.2 ≠ 0 := by
    rw [Ne,Prod.ext_iff] at hp
    simp only at hp
    have := Nat.mul_le_mul_right p.1 ha
    have := Nat.mul_le_mul_right p.2 hb
    omega
  have he := read_mono a b u p 0
  rw [if_neg hn] at he
  simpa [readAt] using he

lemma law_zero (N : ℕ) (hN : 0 < N) (hk : 0 < k)
    (z : Fin l → UnitAddCircle) (u : Fin k → UnitAddCircle) :
    representsZero (lawOf (listed N z u)) := by
  let γ := listed N z u
  have : Nonempty (Fin l ⊕ Fin k) := ⟨Sum.inr ⟨0,hk⟩⟩
  have hm (i) := (γ i).continuous.measurable
  refine ⟨mixture_prob haarAddCircle _ hm,?_⟩
  intro p hp
  rw [lawOf, mixture_integral _ _ hm (monomial p).continuous, integral_finsetSum _
    (fun _ _ => circleInt (by fun_prop))]
  apply smul_eq_zero_of_right
  apply Finset.sum_eq_zero
  intro i _
  cases i with
  | inl i => exact path_zero 1 1 (by omega) (by omega) (z i) p hp
  | inr i => exact path_zero N (N+1) hN (by omega) (u i) p hp

def originDeg (N l k : ℕ) := N*l + offset N k

lemma kernel_rows (N F : ℕ) (hN : 2 ≤ N) (hF : F = N*N-N-1) (hk : 0 < k)
    (z : Fin l → UnitAddCircle) (u : Fin k → UnitAddCircle) (W : Poly)
    (hw : W ≠ 0) (hw' : W.coeff 0 = 1) (hd : W.natDegree = l)
    (hi : Function.Injective (fun i => fourier 1 (z i))) (hz : ∀ i, W.eval (fourier 1 (z i)) = 0)
    (hinj : Function.Injective (fun i => fourier 1 (u i) ^ N))
    (f : Ambient) (hf : f ∈ AP)
    (h : ∀ i, ∀ j ≤ originDeg N l k + F, readAt (listed N z u i) j f = 0) :
    ∃ q : Poly, supportedOnCurve N q ∧
      ∀ j ≤ F, readAt (tracePath N) (originDeg N l k + j) f = (W*q).coeff j := by
  let m := originDeg N l k + F + 1 - l
  have he : l+m = originDeg N l k + F + 1 := by
    have := Nat.mul_le_mul_right l hN
    unfold m originDeg
    omega
  obtain ⟨U,hu,hl,hp⟩ := row_rep N (l+m) (by omega) f hf
  have hs (d : ℕ) (hd : d < l+m) (i : Fin l) : (U d).eval (fourier 1 (z i)) = 0 := by
    rw [← hl d hd]
    exact h (.inl i) d (by omega)
  have ht (i : Fin k) (j : ℕ) (hj : j ≤ N*l + (offset N k + F)) :
      (fan N (l+m) U (fourier 1 (u i))).coeff j = 0 := by
    rw [← hp j (by unfold originDeg at he; omega)]
    exact h (.inr i) j (by unfold originDeg; omega)
  obtain ⟨q,hq,ha⟩ := curve_kernel hw hw' hd hi hz N m F k hk hN hF
    (fun i => fourier 1 (u i)) (fun i => norm_ne_zero_iff.mp (by rw [unitCharNorm]; norm_num))
    hinj U hu hs ht
  refine ⟨q,hq,?_⟩
  intro j hj
  have hzero : fourier 1 (0 : UnitAddCircle) = 1 := by simp
  rw [tracePath, hp _ (by omega), hzero, ha, originDeg, add_comm _ j, Polynomial.coeff_X_pow_mul]

end

lemma eval_low_prod (D W q : Poly) (F : ℕ) (he : ∀ j ≤ F, W.coeff j = D.coeff j)
    (j : ℕ) (hj : j ≤ F) : (W*q).coeff j = (D*q).coeff j := by
  rw [Polynomial.coeff_mul,Polynomial.coeff_mul]
  apply Finset.sum_congr rfl
  intro k hk
  simp at hk
  rw [he k.1 (by omega)]

section
open AddCircle
variable {ι : Type} [Fintype ι]

def sense (γ : C(UnitAddCircle,Pair)) (a : ℕ) (r n N : ℕ) : Ambient →ₗ[ℂ] (Fin r → ℂ) :=
  LinearMap.pi fun i : Fin r => readAt γ (a + sel n N i.val)

lemma path_estimate (r n N F a : ℕ) (D W : Poly)
    (he : ∀ j ≤ F, W.coeff j = D.coeff j)
    (hw : windowBound r n N F D) (γ : ι → C(UnitAddCircle,Pair))
    (hk : ∀ f ∈ AP, (∀ i, ∀ j ≤ a+F, readAt (γ i) j f = 0) →
      ∃ q : Poly, supportedOnCurve N q ∧
        ∀ j ≤ F, readAt (tracePath N) (a + j) f = (W*q).coeff j) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ f ∈ AP,
      ∑ i, ‖sense (tracePath N) a r n N f i‖ ≤ 3 * ‖f‖ + L * rms (lawOf γ) f 0 := by
  let C : ↥AP →ₗ[ℂ] (ι × Fin (a+F+1) → ℂ) :=
    LinearMap.pi fun k => (readAt (γ k.1) k.2.val).comp AP.subtype
  let P : ↥AP →ₗ[ℂ] (Fin (F+1) → ℂ) :=
    LinearMap.pi fun j => (readAt (tracePath N) (a+j.val)).comp AP.subtype
  obtain ⟨K,hK,hcorr⟩ := correct_coeff (E := ↥AP) (ι := ι × Fin (a+F+1)) (κ := Fin (F+1)) C P
  obtain ⟨L,hL,hwin⟩ := hw
  let R := Real.sqrt (Fintype.card ι)
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  refine ⟨L*(K*R),by positivity,?_⟩
  intro f hf
  have hb : 0 ≤ rms (lawOf γ) f 0 := Real.sqrt_nonneg _
  obtain ⟨g,hg,hd⟩ := hcorr ⟨f,hf⟩ (R*rms (lawOf γ) f 0) (by positivity)
    (fun k => read_bound γ k.1 k.2.val f)
  obtain ⟨q,hq,hq'⟩ := hk g g.property (fun i j hj =>
    congrFun hg (i,⟨j,by omega⟩))
  obtain ⟨p,hp⟩ := along_ap N (N+1) 0 f hf
  have hp' : boundedOnCircle p ‖f‖ := by
    intro w h
    obtain ⟨t,rfl⟩ := unit_param w h
    rw [← hp]
    exact f.norm_coe_le_norm _
  have hc (j : ℕ) : readAt (tracePath N) j f = p.coeff j := read_poly _ _ _ p hp
  have hsmall (j : ℕ) (hj : j ≤ F) :
      ‖p.coeff (a+j) - (D*q).coeff j‖ ≤ K*(R*rms (lawOf γ) f 0) := by
    have heq := eval_low_prod D W q F he j hj
    rw [← heq, ← hc, ← hq' j hj]
    exact hd ⟨j,by omega⟩
  simp only [sense,LinearMap.pi_apply,hc]
  rw [mul_assoc L, mul_assoc K]
  exact hwin p q a _ _ (norm_nonneg _) (by positivity) hp' hq hsmall

end

lemma basis_ap (p : ℕ × ℕ) : monomial p ∈ AP :=
  Submodule.subset_span ⟨p,rfl⟩

lemma mon_eval (p : ℕ × ℕ) (x : Pair) :
    monomial p x = fourier 1 x.1 ^ p.1 * fourier 1 x.2 ^ p.2 :=
  congrArg₂ (· * ·) (fmPowers _ _) (fmPowers _ _)

lemma ap_one : (1 : Ambient) ∈ AP := by
  have h : (1 : Ambient) = monomial (0,0) := by ext; simp [mon_eval]
  rw [h]
  exact basis_ap _

lemma ap_mul {f g : Ambient} (hf : f ∈ AP) (hg : g ∈ AP) : f*g ∈ AP := by
  induction hf using Submodule.span_induction with
  | zero => rw [zero_mul]; exact AP.zero_mem
  | add a b _ _ ha hb => rw [add_mul]; exact AP.add_mem ha hb
  | smul a f _ ih => rw [smul_mul_assoc]; exact AP.smul_mem _ ih
  | mem f hf =>
    obtain ⟨p,rfl⟩ := hf
    induction hg using Submodule.span_induction with
    | zero => rw [mul_zero]; exact AP.zero_mem
    | add a b _ _ ha hb => rw [mul_add]; exact AP.add_mem ha hb
    | smul a g _ ih => rw [mul_smul_comm]; exact AP.smul_mem _ ih
    | mem g hg =>
      obtain ⟨q,rfl⟩ := hg
      have h : monomial p * monomial q = monomial (p+q) := by
        ext
        simp only [ContinuousMap.mul_apply,mon_eval,Prod.fst_add,Prod.snd_add,pow_add]
        ring
      rw [h]
      exact basis_ap _

lemma ap_prod {ι : Type} (s : Finset ι) (f : ι → Ambient) (hf : ∀ i, f i ∈ AP) :
    ∏ i ∈ s, f i ∈ AP := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact ap_one
  | @insert a s ha ih => rw [Finset.prod_insert ha]; exact ap_mul (hf a) ih

lemma ap_lift (N : ℕ) (q : Poly) (hq : supportedOnCurve N q) :
    ∃ f ∈ AP, ∀ t, f (tracePath N t) = q.eval (fourier 1 t) := by
  have h (j : ℕ) : ∃ p : ℕ × ℕ, q.coeff j ≠ 0 → j = N*p.1+(N+1)*p.2 := by
    by_cases hj : q.coeff j = 0
    · exact ⟨(0,0),fun hn => (hn hj).elim⟩
    obtain ⟨a,b,he⟩ := hq j hj
    exact ⟨(a,b),fun _ => he⟩
  choose p hp using h
  let m := q.natDegree+1
  refine ⟨∑ j ∈ Finset.range m, q.coeff j • monomial (p j),
    AP.sum_mem (fun _ _ => AP.smul_mem _ (basis_ap _)),?_⟩
  intro t
  rw [ContinuousMap.sum_apply, Polynomial.eval_eq_sum_range' (show q.natDegree < m by unfold m; omega)]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : q.coeff j = 0
  · simp [hj]
  rw [ContinuousMap.smul_apply, smul_eq_mul, tracePath, along_mono, fourier_eval_zero, one_pow,
    one_mul, ← hp j hj]

section
open AddCircle

def axisZ (N : ℕ) := monomial (N+1,0)
def axisW (N : ℕ) := monomial (0,N)

lemma axis_val (N : ℕ) (x : Pair) : axisZ N x = fourier 1 x.1 ^ (N+1) ∧
    axisW N x = fourier 1 x.2 ^ N := by simp [axisZ,axisW,mon_eval]

lemma axis_unit (N : ℕ) (x : Pair) : ‖axisZ N x‖ = 1 ∧ ‖axisW N x‖ = 1 := by
  rw [(axis_val N x).1,(axis_val N x).2]
  simp only [norm_pow,unitCharNorm,one_pow,and_self]

lemma axis_along (N : ℕ) (u t : UnitAddCircle) :
    axisZ N (along N (N+1) u t) = fourier 1 t ^ (N*(N+1)) ∧
    axisW N (along N (N+1) u t) = fourier 1 u ^ N * fourier 1 t ^ (N*(N+1)) := by
  rw [(axis_val N _).1,(axis_val N _).2,(along_value _ _ _ _).1,(along_value _ _ _ _).2,
    mul_pow,← pow_mul,← pow_mul, Nat.mul_comm (N+1) N]
  exact ⟨rfl,rfl⟩

lemma on_trace (N : ℕ) (x : Pair) (h : axisZ N x = axisW N x) :
    ∃ t, tracePath N t = x := by
  let z := fourier 1 x.1
  let w := fourier 1 x.2
  have hz : ‖z‖ = 1 := unitCharNorm _ _
  have hw : ‖w‖ = 1 := unitCharNorm _ _
  have hn : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; norm_num)
  obtain ⟨t,ht⟩ := unit_param (w/z) (by rw [norm_div,hw,hz,div_one])
  rw [(axis_val N x).1,(axis_val N x).2] at h
  have he : fourier 1 t ^ N = z := by
    rw [ht,div_pow,div_eq_iff (pow_ne_zero _ hn),mul_comm,← pow_succ]
    exact h.symm
  have hi : Function.Injective (fun t : UnitAddCircle => fourier 1 t) := by
    intro u v huv
    change fourier 1 u = fourier 1 v at huv
    rw [fourier_one,fourier_one] at huv
    exact injective_toCircle one_ne_zero (Subtype.ext huv)
  refine ⟨t,Prod.ext (hi ?_) (hi ?_)⟩
  · exact (along_value N (N+1) 0 t).1.trans he
  · change fourier 1 (tracePath N t).2 = w
    rw [tracePath, (along_value _ _ _ _).2, fourier_eval_zero, one_mul,pow_succ,he,ht,
      mul_div_cancel₀ _ hn]

def localizer (N k : ℕ) : Ambient :=
  ((k+1 : ℕ) : ℂ)⁻¹ • ∑ j ∈ Finset.range (k+1), axisZ N ^ j * axisW N ^ (k-j)

lemma ap_pow {f : Ambient} (hf : f ∈ AP) (j : ℕ) : f^j ∈ AP := by
  induction j with
  | zero => rw [pow_zero]; exact ap_one
  | succ j ih => rw [pow_succ]; exact ap_mul ih hf

lemma local_ap (N k : ℕ) : localizer N k ∈ AP :=
  AP.smul_mem _ (AP.sum_mem (fun _ _ => ap_mul (ap_pow (basis_ap _) _) (ap_pow (basis_ap _) _)))

lemma local_val (N k : ℕ) (x : Pair) :
    localizer N k x = ((∑ j ∈ Finset.range (k+1), axisZ N x ^ j * axisW N x ^ (k-j)) /
      ((k+1 : ℕ) : ℂ)) := by
  simp only [localizer,ContinuousMap.smul_apply,smul_eq_mul,ContinuousMap.sum_apply,
    ContinuousMap.mul_apply,ContinuousMap.pow_apply,div_eq_mul_inv]
  rw [mul_comm]

lemma local_trace (N k : ℕ) (t : UnitAddCircle) :
    localizer N k (tracePath N t) = fourier 1 t ^ offset N k := by
  rw [local_val,tracePath]
  obtain ⟨hz,hw⟩ := axis_along N 0 t
  rw [fourier_eval_zero,one_pow,one_mul] at hw
  simp only [hz,hw]
  have h := geom_sum₂_self (fourier 1 t ^ (N*(N+1))) (k+1)
  rw [Nat.add_sub_cancel] at h
  rw [h,mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)),← pow_mul]
  rfl

lemma local_mul (N k : ℕ) (x : Pair) :
    localizer N k x * (axisZ N x - axisW N x) =
      (axisZ N x ^ (k+1) - axisW N x ^ (k+1)) / ((k+1 : ℕ) : ℂ) := by
  have h := geom_sum₂_mul (axisZ N x) (axisW N x) (k+1)
  rw [Nat.add_sub_cancel] at h
  rw [local_val,div_mul_eq_mul_div,h]

lemma local_norm (N k : ℕ) (x : Pair) : ‖localizer N k x‖ ≤ 1 := by
  obtain ⟨hz,hw⟩ := axis_unit N x
  rw [local_val,norm_div,Complex.norm_natCast,div_le_iff₀ (by positivity),one_mul]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul,norm_pow,hz,hw,one_pow,Finset.sum_const,Finset.card_range,
    nsmul_eq_mul,mul_one]
  exact le_rfl

lemma local_decay (N k : ℕ) (x : Pair) :
    ‖localizer N k x‖ * ‖axisZ N x-axisW N x‖ ≤ 2 / ((k+1 : ℕ) : ℝ) := by
  obtain ⟨hz,hw⟩ := axis_unit N x
  rw [← norm_mul,local_mul,norm_div,Complex.norm_natCast]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine (norm_sub_le _ _).trans ?_
  rw [norm_pow,norm_pow,hz,hw,one_pow]
  norm_num

end

lemma compact_local (N : ℕ) (g : Ambient) (h : ∀ t, ‖g (tracePath N t)‖ ≤ 4) :
    ∃ M : ℕ, ∀ k ≥ M, ‖localizer N k * g‖ ≤ 5 := by
  let s := {x : Pair | 5 ≤ ‖g x‖}
  have hc : IsCompact s := (isClosed_le continuous_const g.continuous.norm).isCompact
  have hs : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ s, δ ≤ ‖axisZ N x - axisW N x‖ := by
    by_cases he : s.Nonempty
    · obtain ⟨x,hx,hδ⟩ := hc.exists_isMinOn he
        (show Continuous (fun x : Pair => ‖axisZ N x-axisW N x‖) by fun_prop).continuousOn
      refine ⟨_,?_,fun y hy => hδ hy⟩
      apply norm_pos_iff.mpr
      intro heq
      obtain ⟨t,rfl⟩ := on_trace N x (sub_eq_zero.mp heq)
      change 5 ≤ ‖g (tracePath N t)‖ at hx
      linarith [h t]
    · exact ⟨1,zero_lt_one,fun x hx => (he ⟨x,hx⟩).elim⟩
  obtain ⟨δ,hδ,hl⟩ := hs
  obtain ⟨M,hM⟩ := exists_nat_gt (2*‖g‖/δ)
  refine ⟨M,?_⟩
  intro k hk
  apply (ContinuousMap.norm_le_of_nonempty _).mpr
  intro x
  rw [ContinuousMap.mul_apply,norm_mul]
  rcases le_total ‖g x‖ 5 with hsmall|hbig
  · exact (mul_le_of_le_one_left (norm_nonneg _) (local_norm N k x)).trans hsmall
  have hh : 2*‖g‖/δ ≤ ((k+1 : ℕ) : ℝ) := hM.le.trans (by exact_mod_cast show M ≤ k+1 by omega)
  have hpos : 0 < ((k+1 : ℕ) : ℝ) := by positivity
  apply (mul_le_mul_iff_left₀ hδ).mp
  calc
    _ = ‖localizer N k x‖*δ * ‖g x‖ := by ring
    _ ≤ 2 / ((k+1 : ℕ) : ℝ) * ‖g‖ := by
      refine mul_le_mul ?_ (g.norm_coe_le_norm x) (norm_nonneg _) (by positivity)
      exact (mul_le_mul_of_nonneg_left (hl x hbig) (norm_nonneg _)).trans (local_decay N k x)
    _ ≤ δ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hpos,mul_comm δ]
      exact (div_le_iff₀ hδ).mp hh
    _ ≤ _ := by linarith

lemma compact_family {r : ℕ} (hr : 0 < r) (N : ℕ) (g : Fin r → Ambient)
    (h : ∀ i t, ‖g i (tracePath N t)‖ ≤ 4) :
    ∃ k : ℕ, 0 < k ∧ ∀ i, ‖localizer N k * g i‖ ≤ 5 := by
  choose M hM using (fun i => compact_local N (g i) (h i))
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ M
    ⟨⟨0,hr⟩,Finset.mem_univ _⟩
  exact ⟨M i + 1, Nat.succ_pos _,fun j => hM j _ ((hi j (Finset.mem_univ _)).trans (Nat.le_succ _))⟩

lemma many_phases (N k : ℕ) (hN : 0 < N) :
    ∃ u : Fin k → UnitAddCircle, Function.Injective (fun i => fourier 1 (u i)^N) ∧
    ∀ i, (fourier 1 (u i)^N)^(k+1) = 1 ∧ fourier 1 (u i)^N ≠ 1 := by
  let m := N*(k+1)
  have hm : m ≠ 0 := by unfold m; positivity
  let w := Complex.exp (2*Real.pi*Complex.I / m)
  have hw : IsPrimitiveRoot w m := Complex.isPrimitiveRoot_exp m hm
  have he (i : Fin k) : ‖w^(i.val+1)‖ = 1 := by rw [norm_pow,hw.norm'_eq_one hm,one_pow]
  choose u hu using (fun i => unit_param _ (he i))
  have hlt (i : Fin k) : (i.val+1)*N < m := by
    unfold m
    rw [mul_comm N]
    exact Nat.mul_lt_mul_of_pos_right (by omega) hN
  refine ⟨u,?_,?_⟩
  · intro i j h
    dsimp only at h
    rw [hu,hu,← pow_mul,← pow_mul] at h
    have hh := hw.pow_inj (hlt i) (hlt j) h
    exact Fin.ext (Nat.succ.inj (Nat.eq_of_mul_eq_mul_right hN hh))
  · intro i
    rw [hu]
    constructor
    · rw [← pow_mul _ N, ← pow_mul, pow_mul', hw.pow_eq_one, one_pow]
    · intro hh
      rw [← pow_mul] at hh
      have ht := hw.pow_inj (hlt i) (Nat.pos_of_ne_zero hm) (hh.trans (pow_zero w).symm)
      exact (Nat.mul_pos (Nat.succ_pos _) hN).ne' ht

lemma local_zero (N k : ℕ) (u t : UnitAddCircle)
    (h : (fourier 1 u^N)^(k+1) = 1) (hn : fourier 1 u^N ≠ 1) :
    localizer N k (along N (N+1) u t) = 0 := by
  have he := local_mul N k (along N (N+1) u t)
  obtain ⟨hz,hw⟩ := axis_along N u t
  rw [hz,hw,mul_pow,h,one_mul,sub_self,zero_div] at he
  apply (mul_eq_zero.mp he).resolve_right
  apply sub_ne_zero.mpr
  intro heq
  have ht : fourier 1 t ≠ 0 := norm_ne_zero_iff.mp (by rw [unitCharNorm]; norm_num)
  exact hn (mul_right_cancel₀ (pow_ne_zero _ ht) (heq.symm.trans (one_mul _).symm))

section

variable {l : ℕ}

def diagPoly (z : Fin l → UnitAddCircle) : Ambient :=
  ∏ i, (monomial (1,0) - (fourier 1 (z i))⁻¹ • monomial (0,1))

lemma diag_ap (z : Fin l → UnitAddCircle) : diagPoly z ∈ AP :=
  ap_prod _ _ (fun _ => AP.sub_mem (basis_ap _) (AP.smul_mem _ (basis_ap _)))

lemma diag_zero (z : Fin l → UnitAddCircle) (i : Fin l) (t : UnitAddCircle) :
    diagPoly z (along 1 1 (z i) t) = 0 := by
  rw [diagPoly, ContinuousMap.prod_apply]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  have hn : fourier 1 (z i) ≠ 0 := norm_ne_zero_iff.mp (by rw [unitCharNorm]; norm_num)
  simp only [ContinuousMap.sub_apply,ContinuousMap.smul_apply,smul_eq_mul,mon_eval,
    (along_value 1 1 (z i) t).1,(along_value 1 1 (z i) t).2,pow_one,pow_zero,
    mul_one,one_mul,inv_mul_cancel_left₀ hn, sub_self]

lemma diag_trace (N : ℕ) (z : Fin l → UnitAddCircle) (W : Poly)
    (hW : W = ∏ i, (1 - Polynomial.C (fourier 1 (z i))⁻¹ * Polynomial.X))
    (t : UnitAddCircle) :
    diagPoly z (tracePath N t) = fourier 1 t ^ (N*l) * W.eval (fourier 1 t) := by
  have he (i : Fin l) : (monomial (1,0) - (fourier 1 (z i))⁻¹ • monomial (0,1)) (tracePath N t)
      = fourier 1 t ^ N * (1 - (fourier 1 (z i))⁻¹ * fourier 1 t) := by
    simp only [ContinuousMap.sub_apply,ContinuousMap.smul_apply,smul_eq_mul,mon_eval,tracePath,
      (along_value N (N+1) 0 t).1,(along_value N (N+1) 0 t).2,pow_zero,
      fourier_eval_zero,mul_one,one_mul,pow_succ]
    ring
  rw [diagPoly, ContinuousMap.prod_apply,hW,Polynomial.eval_prod]
  simp only [he, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,Fintype.card_fin,
    Polynomial.eval_sub,Polynomial.eval_one,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,
    pow_mul]

lemma diag_family (N : ℕ) (z : Fin l → UnitAddCircle) (D W q : Poly)
    (hW : W = ∏ i, (1 - Polynomial.C (fourier 1 (z i))⁻¹ * Polynomial.X))
    (hw : ∀ t : ℂ, ‖t‖ = 1 → ‖W.eval t‖ ≤ 2 * ‖D.eval t‖)
    (hq : supportedOnCurve N q ∧ boundedOnCircle (D*q) 2) :
    ∃ g ∈ AP, (∀ t, ‖g (tracePath N t)‖ ≤ 4) ∧ (∀ i t, g (along 1 1 (z i) t) = 0) ∧
      ∀ t, g (tracePath N t) = fourier 1 t ^ (N*l) * (W*q).eval (fourier 1 t) := by
  obtain ⟨f,hf,he⟩ := ap_lift N q hq.1
  have ht (t : UnitAddCircle) : (diagPoly z * f) (tracePath N t) =
      fourier 1 t ^ (N*l) * (W*q).eval (fourier 1 t) := by
    rw [ContinuousMap.mul_apply, diag_trace N z W hW,he,Polynomial.eval_mul,mul_assoc]
  refine ⟨diagPoly z * f,ap_mul (diag_ap z) hf,?_,?_,ht⟩
  · intro t
    rw [ht,norm_mul,norm_pow,unitCharNorm,one_pow,one_mul,Polynomial.eval_mul,norm_mul]
    have h := hq.2 _ (unitCharNorm 1 t)
    rw [Polynomial.eval_mul,norm_mul] at h
    refine (mul_le_mul_of_nonneg_right (hw _ (unitCharNorm 1 t)) (norm_nonneg _)).trans ?_
    rw [mul_assoc]
    linarith
  · intro i t
    rw [ContinuousMap.mul_apply,diag_zero,zero_mul]

end

lemma toral_points (W : Poly) (ht : toral W) :
    W ≠ 0 ∧ W.coeff 0 = 1 ∧ ∃ (l : ℕ) (z : Fin l → UnitAddCircle), W.natDegree = l ∧
    Function.Injective (fun i => fourier 1 (z i)) ∧ (∀ i, W.eval (fourier 1 (z i)) = 0) ∧
    W = ∏ i, (1 - Polynomial.C (fourier 1 (z i))⁻¹ * Polynomial.X) := by
  obtain ⟨hw,hc,l,u,hd,hi,hn,hz,he⟩ := toral_parameters ht
  choose z h using (fun i => unit_param _ (hn i))
  refine ⟨hw,hc,l,z,hd,?_,?_,?_⟩
  · intro i j hij
    dsimp only at hij
    rw [h,h] at hij
    exact hi hij
  · intro i
    rw [h,hz]
  · simp_rw [h]
    exact he

theorem curveTest (r n N F : ℕ) (hr : 0 < r)
    (hn : n = 4^r) (hN : N = 10*(n+1)) (hF : F = N*N-N-1)
    (D W : Poly) (h : Fin r → Poly) (ht : toral W)
    (he : ∀ j ≤ F, W.coeff j = D.coeff j)
    (hw : ∀ z : ℂ, ‖z‖ = 1 → ‖W.eval z‖ ≤ 2 * ‖D.eval z‖)
    (hb : windowBound r n N F D) (hd : reads r n N D h)
    (hh : ∀ i, supportedOnCurve N (h i) ∧ boundedOnCircle (D*h i) 2) :
    weakTest r AP False := by
  obtain ⟨hw0,hw1,l,z,hl,hi,hz,hW⟩ := toral_points W ht
  choose g hg hnorm hzero hev using (fun i => diag_family N z D W (h i) hW hw (hh i))
  obtain ⟨k,hk,hnorm'⟩ := compact_family hr N g hnorm
  obtain ⟨u,hu,hu'⟩ := many_phases N k (by omega)
  let γ := listed N z u
  let a := originDeg N l k
  have hs := kernel_rows N F (by omega) hF hk z u W hw0 hw1 hl hi hz hu
  obtain ⟨L,hL,hest⟩ := path_estimate r n N F a D W he hb γ hs
  refine ⟨lawOf γ,sense (tracePath N) a r n N,fun j => localizer N k * g j,L,
    law_zero N (by omega) hk z u,hL,?_,?_,?_⟩
  · intro f hf c hc
    rw [hc.resolve_left id]
    exact hest f hf
  · intro j
    refine ⟨ap_mul (local_ap N k) (hg j),hnorm' j,?_⟩
    apply mixture_ae _ (fun i => (γ i : UnitAddCircle → Pair)) (fun i => (γ i).continuous.measurable)
    intro i
    apply Filter.Eventually.of_forall
    intro t
    cases i with
    | inl i =>
      change (localizer N k * g j) (along 1 1 (z i) t) = 0
      rw [ContinuousMap.mul_apply,hzero,mul_zero]
    | inr i =>
      change (localizer N k * g j) (along N (N+1) (u i) t) = 0
      rw [ContinuousMap.mul_apply,local_zero _ _ _ _ (hu' i).1 (hu' i).2,zero_mul]
  · intro i j
    have ht' (t : UnitAddCircle) : (localizer N k * g j) (tracePath N t) =
        ((Polynomial.X : Poly)^a * (W*h j)).eval (fourier 1 t) := by
      rw [ContinuousMap.mul_apply, local_trace, hev, Polynomial.eval_mul (p := Polynomial.X^a), Polynomial.eval_pow,
        Polynomial.eval_X,show a = N*l+offset N k from rfl,pow_add]
      ring
    have hj : sel n N i.val ≤ F := by
      have hmax := (sizeData hN hF).space
      have hsel := pow_lt_pow_right₀ (show 1 < (4:ℕ) by norm_num) i.isLt
      unfold sel
      nlinarith
    rw [sense,LinearMap.pi_apply, read_poly _ _ _ _ ht',add_comm a,Polynomial.coeff_X_pow_mul,
      eval_low_prod D W _ F he _ hj, hd]

section
open AddCircle

def halfPoint (x : UnitAddCircle) : UnitAddCircle :=
  (((measurableEquivIco 1 0 x).val / 2 : ℝ) : UnitAddCircle)

lemma half_meas : Measurable halfPoint := by
  unfold halfPoint
  exact AddCircle.measurable_mk'.comp
    ((measurable_subtype_coe.comp (measurableEquivIco 1 0).measurable).div_const 2)

lemma half_twice (x : UnitAddCircle) : halfPoint x + halfPoint x = x := by
  unfold halfPoint
  rw [← AddCircle.coe_add, add_halves]
  exact (measurableEquivIco 1 0).left_inv x

def branch (i : Bool) (x : UnitAddCircle) : UnitAddCircle :=
  if i then halfPoint x + ((1/2 : ℝ) : UnitAddCircle) else halfPoint x

lemma branch_meas (i : Bool) : Measurable (branch i) := by
  cases i
  · exact half_meas
  · exact half_meas.add_const _

lemma branch_twice (i : Bool) (x : UnitAddCircle) : branch i x + branch i x = x := by
  cases i
  · exact half_twice x
  · simp only [branch, if_true]
    rw [add_add_add_comm, half_twice, ← AddCircle.coe_add, add_halves, AddCircle.coe_period, add_zero]

lemma half_flip (x : UnitAddCircle) :
    fourier 1 (branch true x) = -fourier 1 (branch false x) := by
  have h := fourier_add_half_inv_index (n := 1) (by decide) (by norm_num : (0:ℝ) < 1)
    (halfPoint x)
  rw [Int.cast_one, div_one] at h
  exact h

abbrev Signs := Bool × Bool

def liftPoint (i : Signs) (x : Pair) : Pair := (branch i.1 x.1, branch i.2 x.2)

lemma lift_meas (i : Signs) : Measurable (liftPoint i) :=
  ((branch_meas i.1).comp measurable_fst).prodMk ((branch_meas i.2).comp measurable_snd)

lemma lift_twice (i : Signs) (x : Pair) : liftPoint i x + liftPoint i x = x :=
  Prod.ext (branch_twice _ _) (branch_twice _ _)

lemma mono_apply (p : ℕ × ℕ) (x : Pair) :
    monomial p x = fourier 1 x.1 ^ p.1 * fourier 1 x.2 ^ p.2 :=
  congrArg₂ (· * ·) (fmPowers _ _) (fmPowers _ _)

lemma mono_norm (p : ℕ × ℕ) (x : Pair) : ‖monomial p x‖ = 1 := by
  rw [mono_apply, norm_mul, norm_pow, norm_pow, unitCharNorm, unitCharNorm, one_pow, one_pow, one_mul]

lemma char_square (x : UnitAddCircle) :
    fourier 1 (x+x) = fourier 1 x ^ 2 := by
  simp only [fourier_one, toCircle_add, Circle.coe_mul, sq]

lemma branch_square (i : Bool) (x : UnitAddCircle) :
    fourier 1 (branch i x) ^ 2 = fourier 1 x := by
  rw [← char_square, branch_twice]

lemma even_average (x : UnitAddCircle) (k : ℕ) :
    (∑ i : Bool, fourier 1 (branch i x) ^ k) =
      if k % 2 = 0 then 2 * fourier 1 x ^ (k/2) else 0 := by
  rw [Fintype.sum_bool]
  split
  · rename_i h
    have hp (i : Bool) : fourier 1 (branch i x)^k = fourier 1 x^(k/2) := by
      conv_lhs => rw [show k = 2*(k/2) by omega, pow_mul, branch_square]
    rw [hp,hp,two_mul]
  · rename_i h
    have hp (i : Bool) : fourier 1 (branch i x)^k =
        fourier 1 x^(k/2) * fourier 1 (branch i x) := by
      conv_lhs => rw [show k = 2*(k/2)+1 by omega, pow_succ, pow_mul, branch_square]
    rw [hp,hp,half_flip,mul_neg,neg_add_cancel]

lemma odd_average (x : UnitAddCircle) (k : ℕ) :
    (∑ i : Bool, fourier 1 (branch i x) ^ k / fourier 1 (branch i x)) =
      if k % 2 = 1 then 2 * fourier 1 x ^ (k/2) else 0 := by
  rw [Fintype.sum_bool]
  split
  · rename_i h
    have hp (i : Bool) : fourier 1 (branch i x)^k / fourier 1 (branch i x) =
        fourier 1 x^(k/2) := by
      have hn : fourier 1 (branch i x) ≠ 0 := norm_ne_zero_iff.mp (by rw [unitCharNorm]; norm_num)
      conv_lhs => rw [show k = 2*(k/2)+1 by omega, pow_succ, pow_mul, branch_square, mul_div_cancel_right₀ _ hn]
    rw [hp,hp,two_mul]
  · rename_i h
    have hp (i : Bool) : fourier 1 (branch i x)^k = fourier 1 x^(k/2) := by
      conv_lhs => rw [show k = 2*(k/2) by omega, pow_mul, branch_square]
    rw [hp,hp,half_flip,div_neg_eq_neg_div,neg_add_cancel]

lemma even_pair (p : ℕ × ℕ) (x : Pair) :
    (∑ i : Signs, monomial p (liftPoint i x)) =
      if p.1 % 2 = 0 ∧ p.2 % 2 = 0 then 4 * monomial (p.1/2,p.2/2) x else 0 := by
  simp only [Fintype.sum_prod_type, mono_apply, liftPoint, ← Finset.mul_sum, ← Finset.sum_mul,
    even_average]
  split_ifs <;> first | ring1 | grind

def oddPart (f : Ambient) (x : Pair) : ℂ :=
  (∑ i : Signs, f (liftPoint i x) / monomial (1,1) (liftPoint i x)) / 4

lemma odd_pair (p : ℕ × ℕ) (x : Pair) :
    oddPart (monomial p) x =
      if p.1 % 2 = 1 ∧ p.2 % 2 = 1 then monomial (p.1/2,p.2/2) x else 0 := by
  simp only [oddPart, Fintype.sum_prod_type, mono_apply, liftPoint, pow_one,
    ← div_mul_div_comm, ← Finset.mul_sum, ← Finset.sum_mul, odd_average]
  split_ifs <;> first | ring1 | grind

end

section

def oddFn : Ambient →ₗ[ℂ] (Pair → ℂ) where
  toFun := oddPart
  map_add' := by
    intro f g
    funext x
    simp only [oddPart, ContinuousMap.add_apply, Pi.add_apply, add_div, Finset.sum_add_distrib]
  map_smul' := by
    intro a f
    funext x
    simp only [oddPart, ContinuousMap.smul_apply, Pi.smul_apply, RingHom.id_apply, smul_eq_mul,
      mul_div_assoc, ← Finset.mul_sum]

def asFn : Ambient →ₗ[ℂ] (Pair → ℂ) where
  toFun f := f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma odd_range (f : Ambient) (hf : f ∈ AP) : ∃ g ∈ AP, oddFn f = asFn g := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨p,rfl⟩ := hf
    by_cases h : p.1 % 2 = 1 ∧ p.2 % 2 = 1
    · refine ⟨monomial (p.1/2,p.2/2),Submodule.subset_span ⟨_,rfl⟩,?_⟩
      funext x
      exact (odd_pair p x).trans (if_pos h)
    · refine ⟨0,AP.zero_mem,?_⟩
      funext x
      exact (odd_pair p x).trans (if_neg h)
  | zero => exact ⟨0,AP.zero_mem,by rw [map_zero,map_zero]⟩
  | add f g _ _ ih ik =>
    obtain ⟨u,hu,he⟩ := ih
    obtain ⟨v,hv,hv'⟩ := ik
    exact ⟨u+v,AP.add_mem hu hv,by rw [map_add,he,hv',map_add]⟩
  | smul a f _ ih =>
    obtain ⟨g,hg,he⟩ := ih
    exact ⟨a • g,AP.smul_mem _ hg,by rw [map_smul,he,map_smul]⟩

lemma odd_map : ∃ J : Ambient →ₗ[ℂ] Ambient, ∀ f ∈ AP, J f ∈ AP ∧
    ∀ x, J f x = oddPart f x := by
  have hi : Function.Injective asFn := fun _ _ h => ContinuousMap.ext (congrFun h)
  obtain ⟨L,hL⟩ := asFn.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  refine ⟨L.comp oddFn,?_⟩
  intro f hf
  obtain ⟨g,hg,he⟩ := odd_range f hf
  have he' : (L.comp oddFn) f = g := by
    rw [LinearMap.comp_apply, he, ← LinearMap.comp_apply, hL, LinearMap.id_apply]
  rw [he']
  exact ⟨hg,fun x => (congrFun he x).symm⟩

def inflate : Ambient →ₗ[ℂ] Ambient where
  toFun f := ⟨fun x => monomial (1,1) x * f (x+x),by fun_prop⟩
  map_add' := by
    intro f g
    ext x
    exact mul_add _ _ _
  map_smul' := by
    intro a f
    ext x
    exact mul_left_comm _ _ _

lemma inflate_mono (p : ℕ × ℕ) :
    inflate (monomial p) = monomial (2*p.1+1,2*p.2+1) := by
  ext x
  change monomial (1,1) x * monomial p (x+x) = _
  simp only [mono_apply, Prod.fst_add, Prod.snd_add, char_square, pow_succ, pow_mul]
  ring

lemma inflate_mem (f : Ambient) (hf : f ∈ AP) : inflate f ∈ StrictAP ∧ inflate f ∈ AP := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨p,rfl⟩ := hf
    rw [inflate_mono]
    exact ⟨Submodule.subset_span ⟨(2*p.1,2*p.2),rfl⟩,Submodule.subset_span ⟨_,rfl⟩⟩
  | zero => rw [map_zero]; exact ⟨StrictAP.zero_mem,AP.zero_mem⟩
  | add f g _ _ ih ik =>
    rw [map_add]
    exact ⟨StrictAP.add_mem ih.1 ik.1,AP.add_mem ih.2 ik.2⟩
  | smul a f _ ih =>
    rw [map_smul]
    exact ⟨StrictAP.smul_mem a ih.1,AP.smul_mem a ih.2⟩

lemma odd_inflate (f : Ambient) (x : Pair) : oddPart (inflate f) x = f x := by
  have he (i : Signs) : inflate f (liftPoint i x) / monomial (1,1) (liftPoint i x) = f x := by
    change monomial (1,1) _ * f (liftPoint i x + liftPoint i x) / _ = _
    rw [lift_twice, mul_div_cancel_left₀ _ (norm_ne_zero_iff.mp (by rw [mono_norm]; norm_num))]
  simp only [oddPart, he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  norm_num [Signs]

lemma norm_inflate (f : Ambient) : ‖inflate f‖ ≤ ‖f‖ := by
  apply (ContinuousMap.norm_le_of_nonempty _).mpr
  intro x
  change ‖monomial (1,1) x * f (x+x)‖ ≤ _
  rw [norm_mul, mono_norm, one_mul]
  exact f.norm_coe_le_norm _

lemma norm_odd (f : Ambient) (x : Pair) : ‖oddPart f x‖ ≤ ‖f‖ := by
  rw [oddPart, norm_div]
  norm_num
  rw [div_le_iff₀ (by norm_num)]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i : Signs, ‖f‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_div, mono_norm, div_one]
      exact f.norm_coe_le_norm _
    _ = _ := by simp [Signs, nsmul_eq_mul, mul_comm]

end

section

lemma lift_zero {μ : Measure Pair} (hμ : representsZero μ) :
    representsZero (mixture μ liftPoint) := by
  let := hμ.1
  refine ⟨mixture_prob μ _ lift_meas,?_⟩
  intro p hp
  rw [mixture_integral μ liftPoint lift_meas (monomial p).continuous]
  simp_rw [even_pair]
  by_cases he : p.1 % 2 = 0 ∧ p.2 % 2 = 0
  · have hn : (p.1/2,p.2/2) ≠ (0,0) := by
      rw [Ne,Prod.ext_iff] at hp ⊢
      simp only at hp ⊢
      omega
    simp only [if_pos he, integral_const_mul, hμ.2 _ hn, mul_zero, smul_zero]
  · simp only [if_neg he, integral_zero, smul_zero]

lemma odd_constant (x : Pair) (c : ℂ) :
    ∑ i : Signs, c / monomial (1,1) (liftPoint i x) = 0 := by
  have h := odd_pair (0,0) x
  rw [oddPart] at h
  have h0 (y : Pair) : monomial (0,0) y = 1 := by simp [mono_apply]
  simp only [h0] at h
  norm_num at h
  calc
    _ = c * ∑ i : Signs, 1 / monomial (1,1) (liftPoint i x) := by
      rw [Finset.mul_sum]
      simp only [← mul_div_assoc, mul_one]
    _ = 0 := by simpa using congrArg (c * ·) h

lemma odd_sq (f : Ambient) (x : Pair) (c : ℂ) :
    ‖oddPart f x‖^2 ≤ (4:ℝ)⁻¹ * ∑ i : Signs, ‖f (liftPoint i x)-c‖^2 := by
  let d (i : Signs) := (f (liftPoint i x)-c) / monomial (1,1) (liftPoint i x)
  have he : oddPart f x = (∑ i, d i)/4 := by
    simp only [d, sub_div, Finset.sum_sub_distrib, odd_constant, sub_zero, oddPart]
  have hc : (Finset.univ : Finset Signs).card = 4 := by simp [Signs]
  have hs := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => ‖d i‖)
  have hb := (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le Finset.univ d) 2).trans hs
  have hn (i : Signs) : ‖d i‖ = ‖f (liftPoint i x)-c‖ := by
    simp only [d, norm_div, mono_norm, div_one]
  simp only [hc, hn] at hb
  rw [he,norm_div]
  norm_num at hb ⊢
  linarith

lemma odd_rms (μ : Measure Pair) [IsProbabilityMeasure μ] (f g : Ambient) (c : ℂ)
    (h : ∀ x, g x = oddPart f x) : rms μ g 0 ≤ rms (mixture μ liftPoint) f c := by
  have hf : Continuous (fun y => ‖f y-c‖^2) := by fun_prop
  have hg : Continuous (fun y => ‖g y-(0:ℂ)‖^2) := by fun_prop
  unfold rms
  apply Real.sqrt_le_sqrt
  rw [mixture_integral μ liftPoint lift_meas hf, smul_eq_mul, ← integral_const_mul]
  apply integral_mono (hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((integrable_finsetSum _ (fun i _ => mix_int μ _ (lift_meas i) hf)).const_mul _)
  intro x
  have hc : Fintype.card Signs = 4 := by simp [Signs]
  change ‖g x - 0‖^2 ≤ (Fintype.card Signs : ℝ)⁻¹ * ∑ i : Signs, ‖f (liftPoint i x)-c‖^2
  rw [sub_zero, h, hc]
  norm_num
  simpa only [one_div] using odd_sq f x c

end

theorem oddTest (r : ℕ) (h : weakTest r AP False) : weakTest r StrictAP True := by
  obtain ⟨μ,V,y,L,hμ,hL,hv,hy,he⟩ := h
  let := hμ.1
  obtain ⟨J,hJ⟩ := odd_map
  refine ⟨mixture μ liftPoint, V.comp J, fun i => inflate (y i), L,
    lift_zero hμ, hL, ?_, ?_, ?_⟩
  · intro f hf c _
    obtain ⟨hg,hg'⟩ := hJ f hf
    have hn : ‖J f‖ ≤ ‖f‖ := (ContinuousMap.norm_le_of_nonempty _).mpr
      (fun x => by rw [hg']; exact norm_odd f x)
    exact (hv _ hg 0 (Or.inr rfl)).trans (add_le_add
      (mul_le_mul_of_nonneg_left hn (by norm_num))
      (mul_le_mul_of_nonneg_left (odd_rms μ f _ c hg') hL))
  · intro i
    obtain ⟨hm,hn,hz⟩ := hy i
    refine ⟨(inflate_mem _ hm).1,(norm_inflate _).trans hn,mixture_ae μ _ lift_meas _ ?_⟩
    intro j
    filter_upwards [hz] with x hx
    change monomial (1,1) (liftPoint j x) * y i (liftPoint j x + liftPoint j x) = 0
    rw [lift_twice, hx, mul_zero]
  · intro i j
    have hj : J (inflate (y j)) = y j := by
      ext x
      rw [(hJ _ (inflate_mem _ (hy j).1).2).2, odd_inflate]
    rw [LinearMap.comp_apply, hj, he]

abbrev Box (m : ℕ) := C(Fin m → Pair, ℂ)

def lastPositive {m : ℕ} (v : Fin m → ℤ) : Prop :=
  ∀ j, v j ≠ 0 → (∀ k, j < k → v k = 0) → 0 < v j

def productChar {m : ℕ} (v w : Fin m → ℤ) : Box m :=
  ⟨fun x => ∏ j, fourier (v j) (x j).1 * fourier (w j) (x j).2, by fun_prop⟩

def orderedSpace (m : ℕ) : Submodule ℂ (Box m) :=
  Submodule.span ℂ {f | ∃ v w, lastPositive v ∧ lastPositive w ∧ f = productChar v w}

section
variable {m : ℕ}

abbrev pairLaw (μ : Measure Pair) (m : ℕ) := Measure.pi (fun _ : Fin m => μ)

def tensorFn (g : Fin m → Ambient) : Box m :=
  ⟨fun y => ∏ i, g i (y i), by fun_prop⟩

variable (μ : Measure Pair) [IsProbabilityMeasure μ]

lemma update_int (j : Fin m) (x : Pair) (f : Box m) :
    Integrable (fun y => f (Function.update y j x)) (pairLaw μ m) :=
  (f.continuous.comp (continuous_id.update j continuous_const)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

def marginal (j : Fin m) : Box m →ₗ[ℂ] Ambient where
  toFun f := ⟨fun x => ∫ y, f (Function.update y j x) ∂pairLaw μ m, by
    have h : Continuous (Function.uncurry fun (x : Pair) (y : Fin m → Pair) =>
        f (Function.update y j x)) := f.continuous.comp (continuous_snd.update j continuous_fst)
    simpa only [Measure.restrict_univ] using continuous_parametric_integral_of_continuous
      (μ := pairLaw μ m) h isCompact_univ⟩
  map_add' f g := by
    ext x
    exact integral_add (update_int μ j x f) (update_int μ j x g)
  map_smul' a f := by
    ext x
    exact integral_smul a (fun y => f (Function.update y j x))

lemma marginal_norm (j : Fin m) (f : Box m) : ‖marginal μ j f‖ ≤ ‖f‖ := by
  apply (ContinuousMap.norm_le_of_nonempty _).mpr
  intro x
  change ‖∫ y, f (Function.update y j x) ∂pairLaw μ m‖ ≤ _
  exact (norm_integral_le_of_norm_le_const
    (Filter.Eventually.of_forall (fun y => f.norm_coe_le_norm (Function.update y j x)))).trans_eq
      (by rw [probReal_univ,mul_one])

lemma tensor_replace (j : Fin m) (g : Fin m → Ambient) (x : Pair) (y : Fin m → Pair) :
    tensorFn g (Function.update y j x) = g j x * ∏ i ∈ Finset.univ.erase j, g i (y i) := by
  change (∏ i, g i (Function.update y j x i)) = _
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), Function.update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]

lemma prod_integral_except (j : Fin m) (g : Fin m → Pair → ℂ) (h : Pair → ℂ) :
    (∫ y, h (y j) * ∏ i ∈ Finset.univ.erase j, g i (y i) ∂pairLaw μ m) =
      (∫ x, h x ∂μ) * ∏ i ∈ Finset.univ.erase j, ∫ x, g i x ∂μ := by
  let a : Fin m → Pair → ℂ := Function.update g j h
  have he (y : Fin m → Pair) : h (y j) * ∏ i ∈ Finset.univ.erase j, g i (y i) =
      ∏ i, a i (y i) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    unfold a
    rw [Function.update_self]
    congr 1
    apply Finset.prod_congr rfl
    intro i hi
    rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
  simp_rw [he]
  rw [integral_fintype_prod_eq_prod (E := fun _ : Fin m => Pair) a,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  unfold a
  rw [Function.update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]

lemma marginal_tensor (j : Fin m) (g : Fin m → Ambient) (x : Pair) :
    marginal μ j (tensorFn g) x = g j x * ∏ i ∈ Finset.univ.erase j, ∫ y, g i y ∂μ := by
  change (∫ y, tensorFn g (Function.update y j x) ∂pairLaw μ m) = _
  simp_rw [tensor_replace]
  simpa using prod_integral_except μ j (fun i => g i) (fun _ => g j x)

lemma integral_marginal_tensor (j : Fin m) (g : Fin m → Ambient) (h : Ambient) :
    (∫ y, tensorFn g y * h (y j) ∂pairLaw μ m) =
    ∫ x, marginal μ j (tensorFn g) x * h x ∂μ := by
  have he (y : Fin m → Pair) : tensorFn g y * h (y j) =
      g j (y j) * h (y j) * ∏ i ∈ Finset.univ.erase j, g i (y i) := by
    change (∏ i, g i (y i)) * h (y j) = _
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    ring
  simp_rw [he,marginal_tensor,mul_right_comm (g j _) _ (h _)]
  rw [prod_integral_except μ j (fun i => g i) (fun x => g j x * h x), integral_mul_const]

end

section
variable {m : ℕ} {μ : Measure Pair} [IsProbabilityMeasure μ]

def twoChar (a b : ℤ) : Ambient :=
  ⟨fun x => fourier a x.1 * fourier b x.2,by fun_prop⟩

lemma last_nat {v : Fin m → ℤ} (hv : lastPositive v) (j : Fin m)
    (hj : ∀ k, j < k → v k = 0) : ((v j).toNat : ℤ) = v j := by
  apply Int.toNat_of_nonneg
  by_cases h : v j = 0
  · exact h.ge
  exact (hv j h hj).le

lemma active_ap {v w : Fin m → ℤ} (hv : lastPositive v) (hw : lastPositive w)
    (j : Fin m) (hj : ∀ k, j < k → v k = 0 ∧ w k = 0) :
    twoChar (v j) (w j) = monomial ((v j).toNat,(w j).toNat) := by
  have ha := last_nat hv j (fun k h => (hj k h).1)
  have hb := last_nat hw j (fun k h => (hj k h).2)
  ext x
  change fourier (v j) x.1 * fourier (w j) x.2 =
    fourier ((v j).toNat : ℤ) x.1 * fourier ((w j).toNat : ℤ) x.2
  rw [ha,hb]

lemma ordered_marginal_base (hμ : representsZero μ) (j : Fin m) {v w : Fin m → ℤ}
    (hv : lastPositive v) (hw : lastPositive w) : marginal μ j (productChar v w) ∈ AP := by
  let g (k : Fin m) := twoChar (v k) (w k)
  let C := ∏ i ∈ Finset.univ.erase j, ∫ y, g i y ∂μ
  have he : marginal μ j (productChar v w) = C • g j := by
    ext x
    exact (marginal_tensor μ j g x).trans (mul_comm _ _)
  rw [he]
  by_cases hj : ∀ k, j < k → v k = 0 ∧ w k = 0
  · apply AP.smul_mem
    unfold g
    rw [active_ap hv hw j hj]
    exact Submodule.subset_span ⟨_,rfl⟩
  let s := Finset.univ.filter (fun k => ¬ (v k = 0 ∧ w k = 0))
  have hs : ∃ k ∈ s, j < k := by
    by_contra hn
    exact hj (fun k h => Classical.byContradiction fun hn' => hn ⟨k,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,hn'⟩,h⟩)
  obtain ⟨k,hk,hjk⟩ := hs
  obtain ⟨i,hi,hmax⟩ := Finset.exists_max_image s id ⟨k,hk⟩
  have hij : j < i := hjk.trans_le (hmax k hk)
  have hl : ∀ k, i < k → v k = 0 ∧ w k = 0 := by
    intro k h
    by_contra hn
    exact h.not_ge (hmax k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩))
  have hne : ((v i).toNat,(w i).toNat) ≠ (0,0) := by
    have h₁ := last_nat hv i (fun k h => (hl k h).1)
    have h₂ := last_nat hw i (fun k h => (hl k h).2)
    have := (Finset.mem_filter.mp hi).2
    rw [Ne,Prod.ext_iff]
    simp only
    omega
  have h0 : C = 0 := by
    apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hij.ne',Finset.mem_univ _⟩)
    unfold g
    rw [active_ap hv hw i hl]
    exact hμ.2 _ hne
  rw [h0,zero_smul ℂ (g j)]
  exact AP.zero_mem

lemma ordered_marginal (hμ : representsZero μ) (j : Fin m) (f : Box m)
    (hf : f ∈ orderedSpace m) : marginal μ j f ∈ AP := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨v,w,hv,hw,rfl⟩ := hf
    exact ordered_marginal_base hμ j hv hw
  | zero => rw [map_zero]; exact AP.zero_mem
  | add f g _ _ ih ik => rw [map_add]; exact AP.add_mem ih ik
  | smul a f _ ih => rw [map_smul]; exact AP.smul_mem _ ih

end

section
variable {m : ℕ} (μ : Measure Pair) [IsProbabilityMeasure μ]

lemma cInt {Z : Type} [TopologicalSpace Z] [CompactSpace Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]
    {E : Type} [NormedAddCommGroup E] {ν : Measure Z} [IsFiniteMeasure ν]
    {f : Z → E} (h : Continuous f) : Integrable f ν :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def tested (f : Box m) : Prop :=
  ∀ (j : Fin m) (h : Ambient), (∫ y, f y * h (y j) ∂pairLaw μ m) =
    ∫ x, marginal μ j f x * h x ∂μ

lemma tested_tensor (g : Fin m → Ambient) : tested μ (tensorFn g) :=
  fun j h => integral_marginal_tensor μ j g h

lemma tested_zero : tested μ (0 : Box m) := by
  intro j h
  simp

lemma tested_add {f g : Box m} (hf : tested μ f) (hg : tested μ g) : tested μ (f+g) := by
  intro j h
  simp only [map_add,ContinuousMap.add_apply,add_mul]
  rw [integral_add (cInt (by fun_prop)) (cInt (by fun_prop)),hf j h,hg j h,
    integral_add (cInt (by fun_prop)) (cInt (by fun_prop))]

lemma tested_smul {f : Box m} (hf : tested μ f) (a : ℂ) : tested μ (a • f) := by
  intro j h
  simp only [map_smul,ContinuousMap.smul_apply,smul_eq_mul,mul_assoc]
  rw [integral_const_mul,hf j h,integral_const_mul]

lemma tested_ordered (f : Box m) (hf : f ∈ orderedSpace m) : tested μ f := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨v,w,_,_,rfl⟩ := hf
    exact tested_tensor μ (fun i => twoChar (v i) (w i))
  | zero => exact tested_zero μ
  | add _ _ _ _ ih ik => exact tested_add μ ih ik
  | smul a _ _ ih => exact tested_smul μ ih a

def byCoord (i : Fin m) (g : Ambient) : Box m := ⟨fun y => g (y i), by fun_prop⟩

lemma coord_tensor (i : Fin m) (g : Ambient) :
    byCoord i g = tensorFn (fun k => if k = i then g else 1) := by
  ext y
  change g (y i) = ∏ k, (if k = i then g else (1:Ambient)) (y k)
  rw [Finset.prod_eq_single_of_mem i (Finset.mem_univ i), if_pos rfl]
  intro k _ hk
  rw [if_neg hk]
  rfl

def coordSum (g : Fin m → Ambient) : Box m := ∑ i, byCoord i (g i)

lemma tested_coordSum (g : Fin m → Ambient) : tested μ (coordSum g) := by
  have hh (s : Finset (Fin m)) : tested μ (∑ i ∈ s, byCoord i (g i)) := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact tested_zero μ
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi,coord_tensor i]
      exact tested_add μ (tested_tensor μ _) ih
  exact hh _

lemma marginal_coord (i j : Fin m) (g : Ambient) (hg : (∫ x, g x ∂μ) = 0) :
    marginal μ j (byCoord i g) = if i = j then g else 0 := by
  rw [coord_tensor]
  ext x
  rw [marginal_tensor]
  by_cases h : i = j
  · subst j
    rw [if_pos rfl,if_pos rfl,Finset.prod_eq_one,mul_one]
    intro k hk
    rw [if_neg (Finset.mem_erase.mp hk).1]
    simp
  · rw [if_neg h,Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨h,Finset.mem_univ _⟩),mul_zero]
    · rfl
    · rw [if_pos rfl,hg]

lemma marginal_sum (g : Fin m → Ambient) (hg : ∀ i, (∫ x, g i x ∂μ) = 0) (j : Fin m) :
    marginal μ j (coordSum g) = g j := by
  rw [coordSum,map_sum]
  simp only [fun i => marginal_coord μ i j (g i) (hg i),Finset.sum_ite_eq',
    Finset.mem_univ,if_true]

end

section
open scoped ComplexConjugate
variable {m : ℕ} (μ : Measure Pair) [IsProbabilityMeasure μ]

lemma tested_inner (f : Box m) (hf : tested μ f) (g : Fin m → Ambient)
    (hg : ∀ i, (∫ x, g i x ∂μ) = 0) (d : ℂ)
    (hd : ∀ j x, marginal μ j f x = g j x + d) :
    (∫ y, f y * conj (coordSum g y) ∂pairLaw μ m) =
      ((∑ j, ∫ x, ‖g j x‖ ^ 2 ∂μ : ℝ) : ℂ) := by
  have he (y : Fin m → Pair) : f y * conj (coordSum g y) =
      ∑ j, f y * conj (g j (y j)) := by
    rw [coordSum,ContinuousMap.sum_apply,map_sum,Finset.mul_sum]
    rfl
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => cInt (by fun_prop)),Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro j _
  let h : Ambient := ⟨fun x => conj (g j x),by fun_prop⟩
  refine (hf j h).trans ?_
  change (∫ x, marginal μ j f x * conj (g j x) ∂μ) = _
  simp_rw [hd,add_mul]
  rw [integral_add (cInt (by fun_prop)) (cInt (by fun_prop)),integral_const_mul,
    integral_conj,hg,map_zero,mul_zero,add_zero]
  simp_rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [integral_complex_ofReal]

lemma tested_bound (f : Box m) (hf : tested μ f) (g : Fin m → Ambient)
    (hg : ∀ i, (∫ x, g i x ∂μ) = 0) (d : ℂ)
    (hd : ∀ j x, marginal μ j f x = g j x + d) :
    ∑ j, ∫ x, ‖g j x‖ ^ 2 ∂μ ≤ ‖f‖ ^ 2 := by
  let S := coordSum g
  have hs : (∫ y, ‖S y‖ ^ 2 ∂pairLaw μ m) = ∑ j, ∫ x, ‖g j x‖ ^ 2 ∂μ := by
    apply Complex.ofReal_injective
    rw [← tested_inner μ S (tested_coordSum μ g) g hg 0
      (by intro j x; rw [show S = coordSum g from rfl,marginal_sum μ g hg,add_zero])]
    change _ = ∫ y, S y * conj (S y) ∂pairLaw μ m
    simp_rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [integral_complex_ofReal]
  have hb : ‖∫ y, f y * conj (S y) ∂pairLaw μ m‖ ≤
      ∫ y, (‖f‖ ^ 2 + ‖S y‖ ^ 2) / 2 ∂pairLaw μ m := by
    refine (norm_integral_le_integral_norm _).trans ?_
    apply integral_mono (cInt (by fun_prop)) (cInt (by fun_prop))
    intro y
    simp only [norm_mul,Complex.norm_conj]
    nlinarith [sq_nonneg (‖f‖ - ‖S y‖),mul_le_mul_of_nonneg_right
      (f.norm_coe_le_norm y) (norm_nonneg (S y))]
  unfold S at hb hs
  rw [tested_inner μ f hf g hg d hd,Complex.norm_real,Real.norm_eq_abs,integral_div,
    integral_add (cInt (by fun_prop)) (cInt (by fun_prop)),hs,integral_const,
    probReal_univ,one_smul] at hb
  linarith [(le_abs_self _).trans hb]

lemma marginal_bessel (f : Box m) (hf : f ∈ orderedSpace m) :
    ∃ c : ℂ, ∑ j, (rms μ (marginal μ j f) c) ^ 2 ≤ ‖f‖ ^ 2 := by
  let d := ∫ y, f y ∂pairLaw μ m
  let g (j : Fin m) := marginal μ j f - ContinuousMap.const Pair d
  have ht := tested_ordered μ f hf
  have hg (i : Fin m) : (∫ x, g i x ∂μ) = 0 := by
    have he : d = ∫ x, marginal μ i f x ∂μ := by simpa [d] using ht i 1
    change (∫ x, marginal μ i f x - d ∂μ) = 0
    rw [integral_sub (cInt (by fun_prop)) (cInt (by fun_prop)),integral_const,probReal_univ,
      one_smul,← he,sub_self]
  refine ⟨d, le_trans (le_of_eq ?_) (tested_bound μ f ht g hg d ?_)⟩
  · apply Finset.sum_congr rfl
    intro j _
    rw [rms,Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))]
    rfl
  · intro j x
    exact (sub_add_cancel _ _).symm

end

section
variable {m r : ℕ} (μ : Measure Pair) [IsProbabilityMeasure μ]

def averageTest (V : Ambient →ₗ[ℂ] (Fin r → ℂ)) : Box m →ₗ[ℂ] (Fin r → ℂ) :=
  (m : ℂ)⁻¹ • ∑ j : Fin m, V.comp (marginal μ j)

lemma avg_eval (V : Ambient →ₗ[ℂ] (Fin r → ℂ)) (f : Box m) (i : Fin r) :
    averageTest μ V f i = (m : ℂ)⁻¹ * ∑ j, V (marginal μ j f) i := by
  simp [averageTest,LinearMap.sum_apply,Finset.sum_apply]

lemma rms_sum_le (a : Fin m → ℝ) (ha : ∀ i, 0 ≤ a i) (L M : ℝ) (hL : 0 ≤ L)
    (hM : 0 ≤ M) (hm : L ^ 2 ≤ (m : ℝ)) (hs : ∑ i, (a i) ^ 2 ≤ M ^ 2) :
    L * ∑ i, a i ≤ (m : ℝ) * M := by
  have hb : (∑ i, a i) ^ 2 ≤ (m : ℝ) * ∑ i, (a i) ^ 2 := by
    simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := a)
  apply (sq_le_sq₀ (mul_nonneg hL (Finset.sum_nonneg fun i _ => ha i)) (by positivity)).mp
  rw [mul_pow,mul_pow,sq (m : ℝ),mul_assoc]
  exact mul_le_mul hm (hb.trans (mul_le_mul_of_nonneg_left hs (by positivity)))
    (sq_nonneg _) (by positivity)

lemma average_bound (hμ : representsZero μ) (V : Ambient →ₗ[ℂ] (Fin r → ℂ))
    (L : ℝ) (hL : 0 ≤ L) (hm : L ^ 2 < (m : ℝ))
    (hV : ∀ f ∈ AP, ∀ c : ℂ, (True ∨ c = 0) →
      ∑ i, ‖V f i‖ ≤ 3 * ‖f‖ + L * rms μ f c)
    (f : Box m) (hf : f ∈ orderedSpace m) :
    ∑ i, ‖averageTest μ V f i‖ ≤ 4 * ‖f‖ := by
  obtain ⟨c,hc⟩ := marginal_bessel μ f hf
  have hp : (0 : ℝ) < m := (sq_nonneg L).trans_lt hm
  simp_rw [avg_eval,norm_mul,norm_inv,Complex.norm_natCast]
  rw [← Finset.mul_sum,inv_mul_le_iff₀ hp]
  calc
    _ ≤ ∑ i, ∑ j, ‖V (marginal μ j f) i‖ := Finset.sum_le_sum fun i _ => norm_sum_le _ _
    _ = ∑ j, ∑ i, ‖V (marginal μ j f) i‖ := Finset.sum_comm
    _ ≤ ∑ j, (3 * ‖f‖ + L * rms μ (marginal μ j f) c) := by
      apply Finset.sum_le_sum
      intro j _
      exact (hV _ (ordered_marginal hμ j f hf) c (Or.inl trivial)).trans
        (add_le_add (mul_le_mul_of_nonneg_left (marginal_norm μ j f) (by norm_num)) le_rfl)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
        nsmul_eq_mul,← Finset.mul_sum]
      have hh := rms_sum_le (fun j => rms μ (marginal μ j f) c)
        (fun _ => Real.sqrt_nonneg _) L ‖f‖ hL (norm_nonneg _) hm.le hc
      linarith

end

section
open scoped ComplexConjugate

def trigSpan := Submodule.span ℂ {f : Ambient | ∃ a b : ℤ, f = twoChar a b}

lemma trig_char (a b : ℤ) : twoChar a b ∈ trigSpan :=
  Submodule.subset_span ⟨a,b,rfl⟩

lemma char_zero : twoChar 0 0 = 1 := by
  ext x
  change fourier 0 x.1 * fourier 0 x.2 = (1 : ℂ)
  rw [fourier_zero,fourier_zero,one_mul]

lemma trig_one : (1 : Ambient) ∈ trigSpan := char_zero ▸ trig_char 0 0

lemma trig_strict {f : Ambient} (hf : f ∈ StrictAP) : f ∈ trigSpan := by
  refine (show StrictAP ≤ trigSpan from Submodule.span_le.mpr ?_) hf
  rintro _ ⟨p,rfl⟩
  exact trig_char _ _

lemma trig_star {f : Ambient} (hf : f ∈ trigSpan) : star f ∈ trigSpan := by
  unfold trigSpan at hf
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨a,b,rfl⟩ := hf
    have he : star (twoChar a b) = twoChar (-a) (-b) := by
      ext x
      change conj (fourier a x.1 * fourier b x.2) = fourier (-a) x.1 * fourier (-b) x.2
      rw [map_mul,fourier_neg,fourier_neg]
    rw [he]
    exact trig_char _ _
  | zero => rw [star_zero]; exact trigSpan.zero_mem
  | add f g _ _ ih ik => rw [star_add]; exact trigSpan.add_mem ih ik
  | smul a f _ ih => rw [star_smul]; exact trigSpan.smul_mem _ ih

lemma trig_mul {f g : Ambient} (hf : f ∈ trigSpan) (hg : g ∈ trigSpan) : f * g ∈ trigSpan := by
  unfold trigSpan at hf hg
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨a,b,rfl⟩ := hf
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨c,d,rfl⟩ := hg
      have he : twoChar a b * twoChar c d = twoChar (a+c) (b+d) := by
        ext x
        change fourier a x.1 * fourier b x.2 * (fourier c x.1 * fourier d x.2) =
          fourier (a+c) x.1 * fourier (b+d) x.2
        rw [fourier_add,fourier_add]
        ring
      rw [he]
      exact trig_char _ _
    | zero => rw [mul_zero]; exact trigSpan.zero_mem
    | add g h _ _ ih ik => rw [mul_add]; exact trigSpan.add_mem ih ik
    | smul c g _ ih => rw [mul_smul_comm]; exact trigSpan.smul_mem _ ih
  | zero => rw [zero_mul]; exact trigSpan.zero_mem
  | add f h _ _ ih ik => rw [add_mul]; exact trigSpan.add_mem ih ik
  | smul c f _ ih => rw [smul_mul_assoc]; exact trigSpan.smul_mem _ ih

lemma trig_pow {f : Ambient} (hf : f ∈ trigSpan) (k : ℕ) : f ^ k ∈ trigSpan := by
  induction k with
  | zero => rw [pow_zero]; exact trig_one
  | succ k ih => rw [pow_succ]; exact trig_mul ih hf

def damp (y : Ambient) (k : ℕ) : Ambient := (1 - (1/25 : ℂ) • (y * star y)) ^ k

lemma damp_trig {y : Ambient} (hy : y ∈ StrictAP) (k : ℕ) : damp y k ∈ trigSpan :=
  trig_pow (trigSpan.sub_mem trig_one (trigSpan.smul_mem _
    (trig_mul (trig_strict hy) (trig_star (trig_strict hy))))) k

lemma damp_apply (y : Ambient) (k : ℕ) (x : Pair) :
    damp y k x = (((1 - ‖y x‖ ^ 2 / 25) ^ k : ℝ) : ℂ) := by
  simp only [damp,ContinuousMap.pow_apply,ContinuousMap.sub_apply,ContinuousMap.one_apply,
    ContinuousMap.smul_apply,smul_eq_mul,ContinuousMap.mul_apply,ContinuousMap.star_apply,
    Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  push_cast
  ring

lemma cutoff (y : Ambient) (hy : y ∈ StrictAP) (hb : ‖y‖ ≤ 5)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ u ∈ trigSpan, (∀ x, y x = 0 → u x = 1) ∧ (∀ x, ‖u x‖ ≤ 1) ∧
      ∀ x, ‖y x‖ ≤ 11/2 * (1 - ‖u x‖) + ε := by
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1/11)
    (show 1 - ε ^ 2 / 25 < 1 by nlinarith)
  have hb' (x : Pair) := (y.norm_coe_le_norm x).trans hb
  have hp (x : Pair) : 0 ≤ 1 - ‖y x‖ ^ 2 / 25 := by nlinarith [hb' x, norm_nonneg (y x)]
  have hn (x : Pair) : ‖damp y k x‖ = (1 - ‖y x‖ ^ 2 / 25) ^ k := by
    rw [damp_apply, Complex.norm_of_nonneg (pow_nonneg (hp x) _)]
  have hle (x : Pair) : ‖damp y k x‖ ≤ 1 := by
    rw [hn]
    exact pow_le_one₀ (hp x) (by nlinarith [sq_nonneg ‖y x‖])
  refine ⟨damp y k,damp_trig hy k,?_,hle,?_⟩
  · intro x hx
    simp [damp_apply,hx]
  intro x
  by_cases h : ‖y x‖ ≤ ε
  · linarith [hle x]
  have hx := (pow_le_pow_left₀ (hp x) (show 1 - ‖y x‖ ^ 2 / 25 ≤
      1 - ε ^ 2 / 25 by nlinarith) k).trans hk.le
  rw [hn]
  linarith [hb' x]

end

section
variable {m : ℕ}

lemma tensor_arg (g : Fin m → Ambient) (j : Fin m) (f : Ambient) (x : Fin m → Pair) :
    tensorFn (Function.update g j f) x = f (x j) * ∏ i ∈ Finset.univ.erase j, g i (x i) := by
  change (∏ i, Function.update g j f i (x i)) = _
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),Function.update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]

lemma tensor_span (S : Fin m → Set Ambient) (p : Submodule ℂ (Box m))
    (hp : ∀ g, (∀ j, g j ∈ S j) → tensorFn g ∈ p)
    (g : Fin m → Ambient) (hg : ∀ j, g j ∈ Submodule.span ℂ (S j)) : tensorFn g ∈ p := by
  have aux (s : Finset (Fin m)) (a : Fin m → Ambient)
      (ha : ∀ j, a j ∈ Submodule.span ℂ (S j)) (hb : ∀ j ∉ s, a j ∈ S j) : tensorFn a ∈ p := by
    induction s using Finset.induction_on generalizing a with
    | empty => exact hp a (fun j => hb j (by simp))
    | @insert i s hi ih =>
      have h : ∀ f ∈ Submodule.span ℂ (S i), tensorFn (Function.update a i f) ∈ p := by
        intro f hf
        induction hf using Submodule.span_induction with
        | mem f hf =>
          apply ih
          · intro j
            by_cases hji : j = i
            · subst j
              rw [Function.update_self]
              exact Submodule.subset_span hf
            rw [Function.update_of_ne hji]
            exact ha j
          · intro j hj
            by_cases hji : j = i
            · subst j
              rwa [Function.update_self]
            rw [Function.update_of_ne hji]
            exact hb j (by simp [hji,hj])
        | zero =>
          have he : tensorFn (Function.update a i 0) = 0 := by
            ext x
            simp [tensor_arg]
          rw [he]
          exact p.zero_mem
        | add f u _ _ jf ju =>
          have he : tensorFn (Function.update a i (f+u)) =
              tensorFn (Function.update a i f) + tensorFn (Function.update a i u) := by
            ext x
            simp [tensor_arg,add_mul]
          rw [he]
          exact p.add_mem jf ju
        | smul c f _ jf =>
          have he : tensorFn (Function.update a i (c • f)) =
              c • tensorFn (Function.update a i f) := by
            ext x
            simp [tensor_arg,smul_eq_mul,mul_assoc]
          rw [he]
          exact p.smul_mem _ jf
      simpa only [Function.update_eq_self] using h _ (ha i)
  exact aux Finset.univ g hg (by simp)

def cutoffRow (j : Fin m) (y u : Ambient) (i : Fin m) : Ambient :=
  if i < j then u else if i = j then y else 1

def cutoffSum (m : ℕ) (y u : Ambient) : Box m := ∑ j : Fin m, tensorFn (cutoffRow j y u)

lemma pos_digit {j : Fin m} {v : Fin m → ℤ} (hj : 0 < v j) (hv : ∀ i, j < i → v i = 0) :
    lastPositive v := by
  intro i hi hl
  rcases lt_trichotomy i j with hij|rfl|hji
  · exact (hj.ne' (hl j hij)).elim
  · exact hj
  · exact (hi (hv i hji)).elim

lemma row_ordered (j : Fin m) (y u : Ambient) (hy : y ∈ StrictAP) (hu : u ∈ trigSpan) :
    tensorFn (cutoffRow j y u) ∈ orderedSpace m := by
  let S (i : Fin m) : Set Ambient := {f | ∃ a b : ℤ, f = twoChar a b ∧
    (i = j → 0 < a ∧ 0 < b) ∧ (j < i → a = 0 ∧ b = 0)}
  apply tensor_span S
  · intro g hg
    change ∀ i, ∃ a b : ℤ, g i = twoChar a b ∧
      (i = j → 0 < a ∧ 0 < b) ∧ (j < i → a = 0 ∧ b = 0) at hg
    choose v w he hpos hzero using hg
    apply Submodule.subset_span
    refine ⟨v,w,pos_digit (hpos j rfl).1 (fun i hi => (hzero i hi).1),
      pos_digit (hpos j rfl).2 (fun i hi => (hzero i hi).2),?_⟩
    rw [funext he]
    rfl
  intro i
  unfold cutoffRow
  rcases lt_trichotomy i j with h|h|h
  · rw [if_pos h]
    refine (show trigSpan ≤ Submodule.span ℂ (S i) from Submodule.span_mono ?_) hu
    rintro f ⟨a,b,rfl⟩
    exact ⟨a,b,rfl,fun he => (h.ne he).elim,fun hl => (h.not_ge hl.le).elim⟩
  · subst j
    rw [if_neg (lt_irrefl _),if_pos rfl]
    refine (show StrictAP ≤ Submodule.span ℂ (S i) from Submodule.span_mono ?_) hy
    rintro f ⟨p,rfl⟩
    exact ⟨↑(p.1+1),↑(p.2+1),rfl,fun _ => ⟨by positivity,by positivity⟩,
      fun hl => (lt_irrefl _ hl).elim⟩
  · rw [if_neg h.not_gt,if_neg h.ne']
    exact Submodule.subset_span ⟨0,0,char_zero.symm,fun he => (h.ne' he).elim,fun _ => ⟨rfl,rfl⟩⟩

end

section
variable {m : ℕ}

lemma cutoffRow_eval (j : Fin m) (y u : Ambient) (x : Fin m → Pair) :
    tensorFn (cutoffRow j y u) x =
      y (x j) * ∏ i ∈ Finset.univ with i < j, u (x i) := by
  change (∏ i, cutoffRow j y u i (x i)) = _
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),Finset.prod_filter,
    ← Finset.mul_prod_erase _ (fun i => if i < j then u (x i) else 1) (Finset.mem_univ j),
    if_neg (lt_irrefl j),one_mul]
  have he : cutoffRow j y u j = y := by simp [cutoffRow]
  rw [he]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  have hij := (Finset.mem_erase.mp hi).1
  by_cases h : i < j <;> simp [cutoffRow,h,hij]

lemma cutoffSum_bound (y u : Ambient) (ε : ℝ) (hε : 0 < ε) (hm : (m : ℝ) * ε ≤ 1/2)
    (hu : ∀ x, ‖u x‖ ≤ 1) (hy : ∀ x, ‖y x‖ ≤ 11/2 * (1 - ‖u x‖) + ε) :
    ‖cutoffSum m y u‖ ≤ 6 := by
  apply (ContinuousMap.norm_le_of_nonempty _).mpr
  intro x
  let a (i : Fin m) := ‖u (x i)‖
  let b (j : Fin m) := ∏ i ∈ Finset.univ with i < j, a i
  have hp (i : Fin m) : 0 ≤ a i := norm_nonneg _
  have hb (j : Fin m) : b j ≤ 1 :=
    Finset.prod_le_one (fun i _ => hp i) (fun i _ => hu _)
  have hb' (j : Fin m) : 0 ≤ b j := Finset.prod_nonneg (fun i _ => hp i)
  have ht : ∑ j, (1 - a j) * b j ≤ 1 := by
    have h := Finset.prod_one_sub_ordered Finset.univ (fun j => 1 - a j)
    simp only [sub_sub_cancel] at h
    unfold b
    linarith [h,Finset.prod_nonneg (s := Finset.univ) (f := a) (fun i _ => hp i)]
  rw [cutoffSum,ContinuousMap.sum_apply]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ j, (11/2 * ((1 - a j) * b j) + ε) := by
      apply Finset.sum_le_sum
      intro j _
      rw [cutoffRow_eval,norm_mul,norm_prod]
      change ‖y (x j)‖ * b j ≤ _
      have h : ‖y (x j)‖ ≤ 11/2 * (1 - a j) + ε := hy _
      nlinarith [mul_le_mul_of_nonneg_right h (hb' j),hb j]
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
        Fintype.card_fin,nsmul_eq_mul]
      linarith

variable (μ : Measure Pair) [IsProbabilityMeasure μ]

lemma cutoffSum_marginal (j : Fin m) (y u : Ambient) (hy : ∀ᵐ x ∂μ, y x = 0)
    (hu : ∀ x, y x = 0 → u x = 1) : marginal μ j (cutoffSum m y u) = y := by
  have h₀ : (∫ x, y x ∂μ) = 0 := by
    rw [integral_congr_ae (g := fun _ => (0 : ℂ)) hy,integral_zero]
  have h₁ : (∫ x, u x ∂μ) = 1 := by
    rw [integral_congr_ae (g := fun _ => (1 : ℂ)) (hy.mono hu)]
    simp
  rw [cutoffSum,map_sum,Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
  · ext x
    rw [marginal_tensor,Finset.prod_eq_one,mul_one]
    · simp [cutoffRow]
    intro i hi
    have hij := (Finset.mem_erase.mp hi).1
    by_cases h : i < j <;> simp [cutoffRow,h,hij,h₁]
  intro i _ hij
  ext x
  rw [marginal_tensor,Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hij,Finset.mem_univ _⟩),mul_zero]
  · rfl
  simp [cutoffRow,h₀]

end

theorem repeatTest (r : ℕ) (hr : 0 < r) (h : weakTest r StrictAP True) :
    ∃ (m : ℕ) (V : Box m →ₗ[ℂ] (Fin r → ℂ)) (Y : Fin r → Box m),
      (∀ f ∈ orderedSpace m, ∑ i, ‖V f i‖ ≤ 4 * ‖f‖) ∧
      (∀ i, Y i ∈ orderedSpace m ∧ ‖Y i‖ ≤ 6) ∧
      ∀ i j, V (Y j) i = if i = j then 1 else 0 := by
  obtain ⟨μ,V,y,L,hμ,hL,hV,hy,hd⟩ := h
  letI := hμ.1
  obtain ⟨m,hm⟩ := exists_nat_gt (L ^ 2)
  have hp : (0 : ℝ) < m := (sq_nonneg L).trans_lt hm
  let ε := 1 / (2 * (m : ℝ))
  have hε : 0 < ε := by unfold ε; positivity
  have hsmall : (m : ℝ) * ε ≤ 1/2 := by
    unfold ε
    apply le_of_eq
    field_simp
  choose u hu hzero hub hyb using fun i => cutoff (y i) (hy i).1 (hy i).2.1 ε hε
  refine ⟨m,averageTest μ V,fun i => cutoffSum m (y i) (u i),
    average_bound μ hμ V L hL hm hV,?_,?_⟩
  · intro i
    exact ⟨Submodule.sum_mem _ (fun j _ => row_ordered j _ _ (hy i).1 (hu i)),
      cutoffSum_bound _ _ ε hε hsmall (hub i) (hyb i)⟩
  intro i j
  rw [avg_eval]
  simp_rw [fun k => cutoffSum_marginal μ k (y j) (u j) (hy j).2.2 (hzero j),hd]
  have hm' : 0 < m := by exact_mod_cast hp
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    inv_mul_cancel_left₀ (by exact_mod_cast hm'.ne' : (m : ℂ) ≠ 0)]

section
variable {m : ℕ}

def radix (k : ℕ) : ℤ := 4 * (k:ℤ) + 2

def pack (k : ℕ) (v : Fin m → ℤ) : ℤ := ∑ j, v j * radix k ^ j.val

lemma pack_sub (k : ℕ) (v w : Fin m → ℤ) :
    pack k (v - w) = pack k v - pack k w := by
  simp [pack,sub_mul,Finset.sum_sub_distrib]

lemma pack_last (k : ℕ) (v : Fin (m+1) → ℤ) :
    pack k v = pack k (fun i : Fin m => v i.castSucc) + v (Fin.last m) * radix k ^ m := by
  unfold pack
  rw [Fin.sum_univ_castSucc]
  rfl

lemma pack_bound (k : ℕ) (v : Fin m → ℤ) (hv : ∀ j, |v j| ≤ 4 * (k:ℤ)) :
    |pack k v| < radix k ^ m := by
  induction m with
  | zero => simp [pack]
  | succ m ih =>
    have hh := ih (fun i : Fin m => v i.castSucc) (fun i => hv _)
    rw [pack_last,pow_succ]
    apply lt_of_le_of_lt (abs_add_le _ _)
    have hr : 0 < radix k := by unfold radix; positivity
    rw [abs_mul,abs_of_pos (pow_pos hr m)]
    have h := mul_le_mul_of_nonneg_right (hv (Fin.last m)) (pow_pos hr m).le
    have he : radix k = 4 * (k:ℤ) + 2 := rfl
    nlinarith [pow_pos hr m,congrArg (fun a => radix k ^ m * a) he]

lemma pack_info (k : ℕ) (v : Fin m → ℤ) (hv : ∀ j, |v j| ≤ 4 * (k:ℤ)) :
    (0 ≤ pack k v ↔ lastPositive v) ∧ (pack k v = 0 → v = 0) := by
  induction m with
  | zero =>
    refine ⟨⟨fun _ i => Fin.elim0 i,fun _ => by simp [pack]⟩,fun _ => ?_⟩
    funext i
    exact Fin.elim0 i
  | succ m ih =>
    let w (i : Fin m) := v i.castSucc
    have hw (i : Fin m) : |w i| ≤ 4 * (k:ℤ) := hv _
    have hb := abs_lt.mp (pack_bound k w hw)
    have hp : 0 < radix k ^ m := pow_pos (by unfold radix; positivity) _
    rw [pack_last]
    change (0 ≤ pack k w + _ ↔ _) ∧ (pack k w + _ = 0 → _)
    by_cases h : v (Fin.last m) = 0
    · rw [h,zero_mul,add_zero,(ih w hw).1]
      refine ⟨⟨?_,?_⟩,?_⟩
      · intro hw' i hi hl
        cases i using Fin.lastCases with
        | last => exact (hi h).elim
        | cast i => exact hw' i hi (fun j hj => hl j.castSucc hj)
      · intro hv' i hi hl
        apply hv' i.castSucc hi
        intro j hj
        cases j using Fin.lastCases with
        | last => exact h
        | cast j => exact hl j hj
      · intro hz
        have hw' := (ih w hw).2 hz
        funext j
        cases j using Fin.lastCases with
        | last => exact h
        | cast j => exact congrFun hw' j
    have hpos : lastPositive v ↔ 0 < v (Fin.last m) := by
      refine ⟨fun hh => hh _ h (fun j hj => (hj.not_ge (Fin.le_last j)).elim),?_⟩
      intro hh i _ hi
      cases i using Fin.lastCases with
      | last => exact hh
      | cast i => exact (h (hi _ (Fin.castSucc_lt_last i))).elim
    rw [hpos]
    rcases lt_or_gt_of_ne h with hh|hh
    · have h' := mul_le_mul_of_nonneg_right (show v (Fin.last m) ≤ -1 by omega) hp.le
      rw [neg_one_mul] at h'
      constructor
      · omega
      · intro hz; exfalso; omega
    · have h' := mul_le_mul_of_nonneg_right (show 1 ≤ v (Fin.last m) by omega) hp.le
      rw [one_mul] at h'
      constructor
      · omega
      · intro hz; exfalso; omega

abbrev Digit (m : ℕ) := (Fin m → ℤ) × (Fin m → ℤ)

def cube (m k : ℕ) : Finset (Digit m) :=
  let s := Fintype.piFinset (fun _ : Fin m => Finset.Icc (-(k:ℤ)) (k:ℤ))
  s ×ˢ s

lemma cube_mem {k : ℕ} {v : Digit m} :
    v ∈ cube m k ↔ (∀ i, |v.1 i| ≤ (k:ℤ)) ∧ (∀ i, |v.2 i| ≤ (k:ℤ)) := by
  simp only [cube,Finset.mem_product,Fintype.mem_piFinset,Finset.mem_Icc,abs_le]

lemma cube_size (m k : ℕ) : (cube m k).card = (2*k+1)^(m+m) := by
  have he : ((k:ℤ)+1- -(k:ℤ)).toNat = 2*k+1 := by omega
  simp only [cube,Finset.card_product,Fintype.card_piFinset_const,Int.card_Icc,he,pow_add]

lemma cube_pos (m k : ℕ) : 0 < (cube m k).card := by rw [cube_size]; positivity

def code (k : ℕ) (a : Digit m) := (pack k a.1,pack k a.2)

lemma code_sub (k : ℕ) (a b : Digit m) : code k (a-b) = code k a - code k b :=
  Prod.ext (pack_sub _ _ _) (pack_sub _ _ _)

lemma pack_inj_sub {k : ℕ} {a b v : Fin m → ℤ} (ha : ∀ j, |a j| ≤ (k:ℤ))
    (hb : ∀ j, |b j| ≤ (k:ℤ)) (hv : ∀ j, |v j| ≤ (k:ℤ))
    (h : pack k (a-b) = pack k v) : a-b = v := by
  apply sub_eq_zero.mp
  apply (pack_info k _ ?_).2
  · rw [pack_sub,h,sub_self]
  intro j
  simp only [Pi.sub_apply]
  have := abs_le.mp (ha j)
  have := abs_le.mp (hb j)
  have := abs_le.mp (hv j)
  rw [abs_le]
  omega

lemma code_inj_sub {k : ℕ} {a b v : Digit m} (ha : a ∈ cube m k)
    (hb : b ∈ cube m k) (hv : v ∈ cube m k) : code k (a-b) = code k v ↔ a-b = v := by
  obtain ⟨ha₁,ha₂⟩ := cube_mem.mp ha
  obtain ⟨hb₁,hb₂⟩ := cube_mem.mp hb
  obtain ⟨hv₁,hv₂⟩ := cube_mem.mp hv
  exact ⟨fun h => Prod.ext (pack_inj_sub ha₁ hb₁ hv₁ (congrArg Prod.fst h))
    (pack_inj_sub ha₂ hb₂ hv₂ (congrArg Prod.snd h)),congrArg _⟩

end

section
variable {m : ℕ}
open scoped ComplexConjugate
open AddCircle

def letter (v : Digit m) := productChar v.1 v.2

def tone (v : ℤ × ℤ) := twoChar v.1 v.2

lemma tone_norm (v : ℤ × ℤ) (x : Pair) : ‖tone v x‖ = 1 := by
  change ‖fourier v.1 x.1 * fourier v.2 x.2‖ = 1
  rw [norm_mul,unitCharNorm,unitCharNorm,one_mul]

lemma tone_sub (v w : ℤ × ℤ) (x : Pair) :
    tone (v-w) x = tone v x * conj (tone w x) := by
  change fourier (v.1-w.1) x.1 * fourier (v.2-w.2) x.2 =
    fourier v.1 x.1 * fourier v.2 x.2 * conj (fourier w.1 x.1 * fourier w.2 x.2)
  simp only [sub_eq_add_neg,fourier_add,fourier_neg,map_mul]
  ring

lemma letter_sub (v w : Digit m) (x : Fin m → Pair) :
    letter (v-w) x = letter v x * conj (letter w x) := by
  change (∏ j, tone (v.1 j-w.1 j,v.2 j-w.2 j) (x j)) =
    (∏ j, tone (v.1 j,v.2 j) (x j)) * conj (∏ j, tone (w.1 j,w.2 j) (x j))
  rw [map_prod,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  exact tone_sub (v.1 j,v.2 j) (w.1 j,w.2 j) _

lemma letter_zero (m : ℕ) : letter (0 : Digit m) = 1 := by
  ext x
  change (∏ j : Fin m, fourier 0 (x j).1 * fourier 0 (x j).2) = (1 : ℂ)
  simp

def plug (m k : ℕ) : Box m →ₗ[ℂ] Ambient where
  toFun f := ⟨fun x => f (fun j => (radix k ^ j.val • x.1,radix k ^ j.val • x.2)),by fun_prop⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma plug_norm (k : ℕ) (f : Box m) : ‖plug m k f‖ ≤ ‖f‖ := by
  apply (ContinuousMap.norm_le_of_nonempty _).mpr
  intro x
  exact f.norm_coe_le_norm _

lemma pack_eval (k : ℕ) (v : Fin m → ℤ) (x : UnitAddCircle) :
    fourier (pack k v) x = ∏ j, fourier (v j) (radix k ^ j.val • x) := by
  have aux (s : Finset (Fin m)) : fourier (∑ j ∈ s, v j * radix k ^ j.val) x =
      ∏ j ∈ s, fourier (v j) (radix k ^ j.val • x) := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty,Finset.prod_empty,fourier_zero]
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi,Finset.prod_insert hi,fourier_add,ih]
      simp only [fourier_apply,mul_smul]
  exact aux _

lemma plug_letter (k : ℕ) (v : Digit m) : plug m k (letter v) = tone (code k v) := by
  ext x
  change (∏ j, fourier (v.1 j) (radix k ^ j.val • x.1) *
    fourier (v.2 j) (radix k ^ j.val • x.2)) =
    fourier (pack k v.1) x.1 * fourier (pack k v.2) x.2
  rw [pack_eval,pack_eval,Finset.prod_mul_distrib]

abbrev torusLaw : Measure Pair := haarAddCircle.prod haarAddCircle

lemma tone_mean (v : ℤ × ℤ) :
    (∫ x, tone v x ∂torusLaw) = if v = 0 then 1 else 0 := by
  have he (d : ℤ) : (∫ x : UnitAddCircle, fourier d x ∂haarAddCircle) =
      if d = 0 then 1 else 0 := by simpa [fm] using fmUnit d
  change (∫ x, fourier v.1 x.1 * fourier v.2 x.2 ∂torusLaw) = _
  rw [integral_prod_mul,he,he]
  simp only [Prod.ext_iff,Prod.fst_zero,Prod.snd_zero]
  split_ifs <;> simp_all

def toneRead (v : ℤ × ℤ) : Ambient →ₗ[ℂ] ℂ where
  toFun f := ∫ x, f x * conj (tone v x) ∂torusLaw
  map_add' f g := by
    simp only [ContinuousMap.add_apply,add_mul]
    rw [integral_add (cInt (by fun_prop)) (cInt (by fun_prop))]
  map_smul' a f := by
    simp only [ContinuousMap.smul_apply,smul_eq_mul,mul_assoc,RingHom.id_apply]
    rw [integral_const_mul]

lemma toneRead_tone (v w : ℤ × ℤ) : toneRead v (tone w) = if v = w then 1 else 0 := by
  change (∫ x, tone w x * conj (tone v x) ∂torusLaw) = _
  simp_rw [← tone_sub,tone_mean,sub_eq_zero,eq_comm (a := w) (b := v)]

lemma toneRead_norm (v : ℤ × ℤ) (f : Ambient) : ‖toneRead v f‖ ≤ 1 * ‖f‖ := by
  change ‖∫ x, f x * conj (tone v x) ∂torusLaw‖ ≤ _
  refine (norm_integral_le_of_norm_le_const (C := ‖f‖)
    (Filter.Eventually.of_forall fun x => ?_)).trans_eq ?_
  · rw [norm_mul,Complex.norm_conj,tone_norm,mul_one]
    exact f.norm_coe_le_norm _
  rw [probReal_univ,mul_one,one_mul]

lemma toneRead_pos (v : ℤ × ℤ) (f : Ambient) (hf : f ∈ bidiskAlgebra)
    (hn : toneRead v f ≠ 0) : 0 ≤ v.1 ∧ 0 ≤ v.2 := by
  by_contra h
  let L := (toneRead v).mkContinuous 1 (toneRead_norm v)
  apply hn
  change f ∈ LinearMap.ker L.toLinearMap
  refine AP.topologicalClosure_minimal (Submodule.span_le.mpr ?_) L.isClosed_ker hf
  rintro _ ⟨p,rfl⟩
  change toneRead v (tone (p.1,p.2)) = 0
  rw [toneRead_tone,if_neg]
  intro he
  apply h
  rw [he]
  exact ⟨by simp,by simp⟩

end

section
variable {m : ℕ}

def decoder (m k : ℕ) : Ambient →ₗ[ℂ] Box m :=
  ((cube m k).card : ℂ)⁻¹ • ∑ b ∈ cube m k, ∑ a ∈ cube m k,
    (toneRead (code k (a-b))).smulRight (letter (a-b))

lemma decoder_apply (k : ℕ) (f : Ambient) : decoder m k f =
    ((cube m k).card : ℂ)⁻¹ • ∑ b ∈ cube m k, ∑ a ∈ cube m k,
      toneRead (code k (a-b)) f • letter (a-b) := by
  simp only [decoder,LinearMap.smul_apply, LinearMap.sum_apply,LinearMap.smulRight_apply]

lemma diff_limit {k : ℕ} {a b : Fin m → ℤ} (ha : ∀ j, |a j| ≤ (k:ℤ))
    (hb : ∀ j, |b j| ≤ (k:ℤ)) : ∀ j, |(a-b) j| ≤ 4 * (k:ℤ) := by
  intro j
  have := abs_le.mp (ha j)
  have := abs_le.mp (hb j)
  rw [Pi.sub_apply,abs_le]
  omega

lemma decoder_ordered (m k : ℕ) (f : Ambient) (hf : f ∈ bidiskAlgebra) :
    decoder m k f ∈ orderedSpace m := by
  rw [decoder_apply]
  apply Submodule.smul_mem
  apply Submodule.sum_mem
  intro b hb
  apply Submodule.sum_mem
  intro a ha
  by_cases h : toneRead (code k (a-b)) f = 0
  · rw [h,zero_smul ℂ (letter (a-b))]
    exact Submodule.zero_mem _
  have hp := toneRead_pos _ f hf h
  obtain ⟨ha₁,ha₂⟩ := cube_mem.mp ha
  obtain ⟨hb₁,hb₂⟩ := cube_mem.mp hb
  apply Submodule.smul_mem
  apply Submodule.subset_span
  exact ⟨a.1-b.1,a.2-b.2,(pack_info k _ (diff_limit ha₁ hb₁)).1.mp hp.1,
    (pack_info k _ (diff_limit ha₂ hb₂)).1.mp hp.2,rfl⟩

def overlap (k : ℕ) (v : Digit m) := (cube m k).filter fun b => v+b ∈ cube m k

lemma decoder_letter_row (k : ℕ) (v : Digit m) (hv : v ∈ cube m k)
    (b : Digit m) (hb : b ∈ cube m k) :
    (∑ a ∈ cube m k, toneRead (code k (a-b)) (tone (code k v)) • letter (a-b)) =
    if v+b ∈ cube m k then letter v else 0 := by
  by_cases hmem : v+b ∈ cube m k
  · rw [if_pos hmem, Finset.sum_eq_single_of_mem (v+b) hmem]
    · rw [add_sub_cancel_right,toneRead_tone,if_pos rfl,one_smul]
    intro a ha hn
    rw [toneRead_tone,if_neg,zero_smul ℂ (letter (a-b))]
    exact fun h => hn (sub_eq_iff_eq_add.mp ((code_inj_sub ha hb hv).mp h))
  rw [if_neg hmem]
  apply Finset.sum_eq_zero
  intro a ha
  rw [toneRead_tone,if_neg,zero_smul ℂ (letter (a-b))]
  intro h
  apply hmem
  rwa [← sub_eq_iff_eq_add.mp ((code_inj_sub ha hb hv).mp h)]

lemma decoder_letter (k : ℕ) (v : Digit m) (hv : v ∈ cube m k) :
    decoder m k (plug m k (letter v)) =
    (((cube m k).card : ℂ)⁻¹ * ((overlap k v).card : ℂ)) • letter v := by
  rw [plug_letter,decoder_apply,mul_smul,Nat.cast_smul_eq_nsmul ℂ (overlap k v).card (letter v)]
  rw [← Finset.sum_const,overlap,Finset.sum_filter]
  congr 1
  exact Finset.sum_congr rfl (fun b hb => decoder_letter_row k v hv b hb)

lemma decoder_one (m k : ℕ) : decoder m k 1 = 1 := by
  have hv : (0 : Digit m) ∈ cube m k := cube_mem.mpr (by simp)
  have ho : overlap k (0 : Digit m) = cube m k := by
    ext b
    simp [overlap]
  have hp := cube_pos m k
  have h := decoder_letter k _ hv
  rw [ho,inv_mul_cancel₀ (by exact_mod_cast hp.ne' : ((cube m k).card : ℂ) ≠ 0),one_smul,letter_zero] at h
  exact h

end

section
open scoped ComplexConjugate
variable {m : ℕ}

def packet (k : ℕ) (x : Fin m → Pair) (z : Pair) (a : Digit m) : ℂ :=
  conj (tone (code k a) z) * letter a x

def density (k : ℕ) (x : Fin m → Pair) (z : Pair) : ℝ :=
  ((cube m k).card : ℝ)⁻¹ * ‖∑ a ∈ cube m k, packet k x z a‖ ^ 2

lemma packet_sub (k : ℕ) (x : Fin m → Pair) (z : Pair) (a b : Digit m) :
    packet k x z (a-b) = conj (packet k x z b) * packet k x z a := by
  unfold packet
  rw [code_sub,tone_sub,letter_sub]
  simp only [map_mul,starRingEnd_self_apply]
  ring

lemma density_expand (k : ℕ) (x : Fin m → Pair) (z : Pair) :
    (density k x z : ℂ) = ((cube m k).card : ℂ)⁻¹ *
      ∑ b ∈ cube m k, ∑ a ∈ cube m k, packet k x z (a-b) := by
  unfold density
  rw [Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_natCast]
  rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,mul_comm (∑ a ∈ cube m k, packet k x z a),
    map_sum,Finset.sum_mul]
  simp_rw [Finset.mul_sum,← packet_sub]

lemma packet_read (k : ℕ) (x : Fin m → Pair) (f : Ambient) (v : Digit m) :
    (∫ z, f z * packet k x z v ∂torusLaw) = toneRead (code k v) f * letter v x := by
  simp only [packet,← mul_assoc]
  rw [integral_mul_const]
  rfl

lemma decoder_integral (k : ℕ) (x : Fin m → Pair) (f : Ambient) :
    decoder m k f x = ∫ z, (density k x z : ℂ) * f z ∂torusLaw := by
  have he (z : Pair) : (density k x z : ℂ) * f z =
      ((cube m k).card : ℂ)⁻¹ * ∑ b ∈ cube m k, ∑ a ∈ cube m k, f z * packet k x z (a-b) := by
    rw [density_expand,mul_assoc,mul_comm _ (f z)]
    simp_rw [Finset.mul_sum]
  have hi (b : Digit m) : Integrable (fun z => ∑ a ∈ cube m k,
      f z * packet k x z (a-b)) torusLaw := cInt (by unfold packet; fun_prop)
  simp_rw [he]
  rw [integral_const_mul,integral_finsetSum _ (fun b _ => hi b),decoder_apply]
  simp only [ContinuousMap.smul_apply,smul_eq_mul,ContinuousMap.sum_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro b _
  rw [integral_finsetSum _ (fun a _ => cInt (by unfold packet; fun_prop))]
  simp_rw [packet_read]

lemma density_int (k : ℕ) (x : Fin m → Pair) : (∫ z, density k x z ∂torusLaw) = 1 := by
  apply Complex.ofReal_injective
  simpa only [decoder_one,ContinuousMap.one_apply,mul_one,integral_complex_ofReal,
    Complex.ofReal_one] using (decoder_integral k x 1).symm

lemma decoder_norm (m k : ℕ) (f : Ambient) : ‖decoder m k f‖ ≤ ‖f‖ := by
  apply (ContinuousMap.norm_le_of_nonempty _).mpr
  intro x
  rw [decoder_integral]
  have hi : Integrable (fun z => density k x z * ‖f‖) torusLaw :=
    cInt (by unfold density packet; fun_prop)
  refine (norm_integral_le_of_norm_le hi (Filter.Eventually.of_forall fun z => ?_)).trans_eq ?_
  · have hp : 0 ≤ density k x z := by unfold density; positivity
    rw [norm_mul,Complex.norm_of_nonneg hp]
    exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) hp
  rw [integral_mul_const,density_int,one_mul]

end

section
open Filter Topology
variable {m : ℕ}

lemma eventually_cube (v : Digit m) : ∀ᶠ k in atTop, v ∈ cube m k := by
  have he (w : Fin m → ℤ) : ∀ᶠ k : ℕ in atTop, ∀ i, |w i| ≤ (k:ℤ) := by
    apply eventually_all.mpr
    intro i
    filter_upwards [eventually_ge_atTop |w i|.toNat] with k hk
    omega
  filter_upwards [he v.1,he v.2] with k h₁ h₂
  exact cube_mem.mpr ⟨h₁,h₂⟩

lemma overlap_lower {v : Digit m} {l k : ℕ} (hv : v ∈ cube m l) (hl : l ≤ k) :
    (cube m (k-l)).card ≤ (overlap k v).card := by
  apply Finset.card_le_card
  intro b hb
  obtain ⟨h₁,h₂⟩ := cube_mem.mp hb
  obtain ⟨h₃,h₄⟩ := cube_mem.mp hv
  apply Finset.mem_filter.mpr
  refine ⟨cube_mem.mpr ⟨fun i => ?_,fun i => ?_⟩,cube_mem.mpr ⟨fun i => ?_,fun i => ?_⟩⟩
  · have := h₁ i
    omega
  · have := h₂ i
    omega
  · change |v.1 i + b.1 i| ≤ (k:ℤ)
    exact (abs_add_le _ _).trans (by have := h₁ i; have := h₃ i; omega)
  · change |v.2 i + b.2 i| ≤ (k:ℤ)
    exact (abs_add_le _ _).trans (by have := h₂ i; have := h₄ i; omega)

lemma overlap_limit (v : Digit m) :
    Tendsto (fun k => ((overlap k v).card : ℝ) / ((cube m k).card : ℝ)) atTop (𝓝 1) := by
  obtain ⟨l,hl⟩ := (eventually_cube v).exists
  have ht : Tendsto (fun k : ℕ => 2*k+1) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun k => by simp only [id]; omega) tendsto_id
  have h₀ : Tendsto (fun k : ℕ => 2*(l:ℝ) / ((2*k+1 : ℕ) : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (2*(l:ℝ))).comp ht
  have he : Tendsto (fun k : ℕ => (1 - 2*(l:ℝ) / ((2*k+1 : ℕ) : ℝ))^(m+m))
      atTop (𝓝 1) := by
    simpa only [sub_zero,one_pow] using
      ((tendsto_const_nhds (x := (1:ℝ))).sub h₀).pow (m+m)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' he tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop l] with k hk
    have hp : (0 : ℝ) < (cube m k).card := by exact_mod_cast cube_pos m k
    refine le_trans (b := ((cube m (k-l)).card : ℝ) / (cube m k).card) ?_
      (div_le_div_of_nonneg_right (by exact_mod_cast overlap_lower hl hk) hp.le)
    rw [cube_size,cube_size,Nat.cast_pow,Nat.cast_pow,← div_pow]
    apply le_of_eq
    congr 1
    push_cast [Nat.cast_sub hk]
    field_simp
    ring
  filter_upwards with k
  have hp : (0 : ℝ) < (cube m k).card := by exact_mod_cast cube_pos m k
  apply (div_le_one hp).mpr
  exact_mod_cast (Finset.card_le_card (show overlap k v ⊆ cube m k from Finset.filter_subset _ _))

lemma plug_analytic (f : Box m) (hf : f ∈ orderedSpace m) :
    ∀ᶠ k in atTop, plug m k f ∈ AP := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨v,w,hv,hw,rfl⟩ := hf
    filter_upwards [eventually_cube (v,w)] with k hk
    obtain ⟨h₁,h₂⟩ := cube_mem.mp hk
    have h₃ : 0 ≤ pack k v := (pack_info k v (fun j => by
      have h : |v j| ≤ (k:ℤ) := h₁ j
      omega)).1.mpr hv
    have h₄ : 0 ≤ pack k w := (pack_info k w (fun j => by
      have h : |w j| ≤ (k:ℤ) := h₂ j
      omega)).1.mpr hw
    change plug m k (letter (v,w)) ∈ AP
    rw [plug_letter]
    apply Submodule.subset_span
    refine ⟨((pack k v).toNat,(pack k w).toNat),?_⟩
    ext x
    change fourier ((pack k v).toNat : ℤ) x.1 * fourier ((pack k w).toNat : ℤ) x.2 =
      fourier (pack k v) x.1 * fourier (pack k w) x.2
    rw [Int.toNat_of_nonneg h₃,Int.toNat_of_nonneg h₄]
  | zero => exact Eventually.of_forall fun k => by rw [map_zero]; exact AP.zero_mem
  | add f g _ _ ih ik =>
    filter_upwards [ih,ik] with k h₁ h₂
    rw [map_add]
    exact AP.add_mem h₁ h₂
  | smul c f _ ih =>
    filter_upwards [ih] with k h
    rw [map_smul]
    exact AP.smul_mem _ h

lemma decoder_limit (f : Box m) (hf : f ∈ orderedSpace m) :
    Tendsto (fun k => decoder m k (plug m k f)) atTop (𝓝 f) := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨v,w,_,_,rfl⟩ := hf
    let p : Digit m := (v,w)
    have he : Tendsto (fun k => ((cube m k).card : ℂ)⁻¹ * ((overlap k p).card : ℂ))
        atTop (𝓝 1) := by
      have h := Complex.continuous_ofReal.continuousAt.tendsto.comp (overlap_limit p)
      simpa only [Function.comp_def,Complex.ofReal_one,Complex.ofReal_div,Complex.ofReal_natCast,
        Complex.ofReal_mul,Complex.ofReal_inv,div_eq_mul_inv,mul_comm] using h
    have h : Tendsto (fun k => (((cube m k).card : ℂ)⁻¹ *
        ((overlap k p).card : ℂ)) • letter p) atTop (𝓝 (letter p)) := by
      simpa only [one_smul] using he.smul (tendsto_const_nhds (x := letter p))
    refine h.congr' ?_
    filter_upwards [eventually_cube p] with k hk
    exact (decoder_letter k p hk).symm
  | zero => simp only [map_zero]; exact tendsto_const_nhds
  | add f g _ _ ih ik =>
    simp only [map_add]
    exact ih.add ik
  | smul c f _ ih =>
    simp only [map_smul]
    exact tendsto_const_nhds.smul ih

open Filter Topology in
theorem encode (r m : ℕ) (Y : Fin r → Box m)
    (hY : ∀ i, Y i ∈ orderedSpace m ∧ ‖Y i‖ ≤ 6) :
    ∃ (R : A →ₗ[ℂ] Box m) (x : Fin r → A),
      (∀ f, R f ∈ orderedSpace m ∧ ‖R f‖ ≤ ‖f‖) ∧
      ∀ i, ‖x i‖ ≤ 6 ∧ ‖R (x i) - Y i‖ ≤ 1/8 := by
  have h (i : Fin r) : ∀ᶠ k in atTop, plug m k (Y i) ∈ AP ∧
      ‖decoder m k (plug m k (Y i)) - Y i‖ ≤ 1/8 := by
    filter_upwards [plug_analytic _ (hY i).1, Metric.tendsto_nhds.mp
      (decoder_limit _ (hY i).1) (1/8) (by norm_num)] with k h₁ h₂
    rw [dist_eq_norm] at h₂
    exact ⟨h₁,h₂.le⟩
  obtain ⟨k,hk⟩ := (eventually_all.mpr h).exists
  refine ⟨(decoder m k).comp bidiskAlgebra.subtype,
    fun i => ⟨plug m k (Y i),AP.le_topologicalClosure (hk i).1⟩,?_,?_⟩
  · intro f
    exact ⟨decoder_ordered m k f f.property,decoder_norm m k f⟩
  intro i
  exact ⟨(plug_norm k (Y i)).trans (hY i).2,(hk i).2⟩

end

def strongTest (r : ℕ) : Prop :=
  ∃ (T : A →ₗ[ℂ] (Fin r → ℂ)) (x : Fin r → A),
    (∀ f, ∑ i, ‖T f i‖ ≤ 4 * ‖f‖) ∧
    ∀ i, ‖x i‖ ≤ 6 ∧ 1/2 ≤ (T (x i) i).re

theorem combine (r m : ℕ) (V : Box m →ₗ[ℂ] (Fin r → ℂ)) (Y : Fin r → Box m)
    (hv : ∀ f ∈ orderedSpace m, ∑ i, ‖V f i‖ ≤ 4 * ‖f‖)
    (hY : ∀ i, Y i ∈ orderedSpace m ∧ ‖Y i‖ ≤ 6)
    (hi : ∀ i j, V (Y j) i = if i = j then 1 else 0)
    (R : A →ₗ[ℂ] Box m) (x : Fin r → A)
    (hR : ∀ f, R f ∈ orderedSpace m ∧ ‖R f‖ ≤ ‖f‖)
    (hx : ∀ i, ‖x i‖ ≤ 6 ∧ ‖R (x i) - Y i‖ ≤ 1/8) :
    strongTest r := by
  refine ⟨V.comp R,x,?_,?_⟩
  · intro f
    exact (hv _ (hR f).1).trans (by gcongr; exact (hR f).2)
  · intro i
    refine ⟨(hx i).1,?_⟩
    have hmem := (orderedSpace m).sub_mem (hY i).1 (hR (x i)).1
    have hle : ‖V (Y i - R (x i)) i‖ ≤ 1/2 := by
      refine (Finset.single_le_sum (f := fun k => ‖V (Y i - R (x i)) k‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_univ i)).trans ((hv _ hmem).trans ?_)
      rw [norm_sub_rev]
      linarith [(hx i).2]
    have h := (Complex.re_le_norm _).trans hle
    simp [map_sub, hi] at h
    change 1/2 ≤ (V (R (x i)) i).re
    linarith

theorem strong (r : ℕ) (hr : 0 < r) : strongTest r := by
  let n := 4^r
  let N := 10*(n+1)
  let F := N*N-N-1
  obtain ⟨D,h,h0,hz,hg,hd,hh⟩ := interpolation r hr n N F rfl rfl rfl
  obtain ⟨W,ht,he,hw⟩ := toralWeight D F h0 hz
  have hb := rieszWindow r n N F hr rfl rfl rfl D hg
  have h1 := curveTest r n N F hr rfl rfl rfl D W h ht he hw hb hd hh
  obtain ⟨m,V,Y,hv,hY,hi⟩ := repeatTest r hr (oddTest r h1)
  obtain ⟨R,x,hR,hx⟩ := encode r m Y hY
  exact combine r m V Y hv hY hi R x hR hx

def pairSum {r : ℕ} (x b : Fin r → A) :=
  ∑ i, PiTensorProduct.tprodL ℂ (E := fun _ : Fin 2 => A) ![x i, b i]

def peaks (r : ℕ) (b : Fin r → A) (w : Fin r → Pair) : Prop :=
  (∀ i j, (b i : Ambient) (w j) = if i = j then 1 else 0) ∧
  ∀ z, ∑ i, ‖(b i : Ambient) z‖ ≤ 1

open scoped ComplexConjugate

lemma rootsOrth {r : ℕ} (hr : 0 < r) {u : ℂ} (hu : IsPrimitiveRoot u r)
    (j k : Fin r) :
    (∑ i : Fin r, (u^j.val)^i.val * conj ((u^k.val)^i.val)) =
      if j = k then (r : ℂ) else 0 := by
  let t := u^j.val * conj (u^k.val)
  have ht : t = 1 ↔ j = k := by
    dsimp [t]
    rw [← Complex.inv_eq_conj (show ‖u^k.val‖ = 1 by
      rw [norm_pow, hu.norm'_eq_one hr.ne', one_pow]),
      mul_inv_eq_one₀ (pow_ne_zero _ (hu.ne_zero hr.ne'))]
    exact ⟨fun h => Fin.ext (hu.pow_inj j.isLt k.isLt h), fun h => by rw [h]⟩
  have ht' : t^r = 1 := by
    unfold t
    rw [mul_pow, ← map_pow, ← pow_mul, ← pow_mul, pow_mul', pow_mul' u k.val,
      hu.pow_eq_one, one_pow, one_pow, map_one, mul_one]
  have hp (i : Fin r) : (u^j.val)^i.val * conj ((u^k.val)^i.val) = t^i.val := by
    unfold t
    rw [map_pow, mul_pow]
  simp_rw [hp]
  rw [Fin.sum_univ_eq_sum_range (fun i => t^i)]
  by_cases h : j = k
  · simp [h, ht.mpr h]
  · rw [if_neg h]
    have e := geom_sum_mul t r
    rw [ht', sub_self] at e
    exact (mul_eq_zero.mp e).resolve_right (sub_ne_zero.mpr (mt ht.mp h))

def ray {r : ℕ} (u z : ℂ) (i : Fin r) : ℂ :=
  (∑ j : Fin r, z^j.val * conj ((u^i.val)^j.val)) / r

lemma ray_point {r : ℕ} (hr : 0 < r) {u : ℂ} (hu : IsPrimitiveRoot u r)
    (i j : Fin r) : ray u (u^j.val) i = if i = j then 1 else 0 := by
  rw [ray, rootsOrth hr hu j i]
  by_cases h : i = j
  · rw [if_pos h.symm, if_pos h, div_self (Nat.cast_ne_zero.mpr hr.ne')]
  · rw [if_neg (Ne.symm h), if_neg h, zero_div]

lemma ray_sum {r : ℕ} (hr : 0 < r) {u z : ℂ} (hu : IsPrimitiveRoot u r)
    (hz : ‖z‖ = 1) :
    (∑ i : Fin r, ‖ray u z i‖^2) = 1 := by
  let d (i j : Fin r) := z^j.val * conj ((u^i.val)^j.val)
  have hd : ∀ j k : Fin r, (∑ i, d i j * conj (d i k)) =
      if k = j then (r : ℂ) else 0 := by
    intro j k
    calc
      _ = (z^j.val * conj (z^k.val)) *
          ∑ i : Fin r, (u^k.val)^i.val * conj ((u^j.val)^i.val) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        unfold d
        rw [map_mul, starRingEnd_self_apply, ← pow_mul, ← pow_mul,
          pow_mul' u i.val j.val, pow_mul' u i.val k.val]
        ring
      _ = _ := by
        rw [rootsOrth hr hu]
        split_ifs with h
        · rw [h, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow, hz]
          simp
        · simp
  have hs : (∑ i : Fin r, (∑ j, d i j) * conj (∑ j, d i j)) = (r : ℂ)^2 := by
    simp_rw [map_sum, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    calc
      _ = ∑ j : Fin r, ∑ k : Fin r, if k = j then (r : ℂ) else 0 := by
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun k _ => hd j k)
      _ = _ := by simp [sq]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_one]
  calc
    _ = (∑ i : Fin r, (∑ j, d i j) * conj (∑ j, d i j)) / (r : ℂ)^2 := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
      change ((∑ j, d i j) / (r : ℂ)) * conj ((∑ j, d i j) / (r : ℂ)) = _
      rw [map_div₀, map_natCast, div_mul_div_comm, sq]
    _ = 1 := by rw [hs, div_self (pow_ne_zero _ (Nat.cast_ne_zero.mpr hr.ne'))]

lemma mono_first (a : ℕ) (x : Pair) : monomial (a,0) x = fourier 1 x.1 ^ a := by
  change fourier (a : ℤ) x.1 * fourier ((0 : ℕ) : ℤ) x.2 = _
  rw [Nat.cast_zero, fourier_zero, mul_one]
  induction a with
  | zero => rw [Nat.cast_zero, fourier_zero, pow_zero]
  | succ a ih => rw [Nat.cast_succ, fourier_add, ih, pow_succ]

def peakPoly {r : ℕ} (u : ℂ) (i : Fin r) : Ambient :=
  ((r : ℂ)^2)⁻¹ • ∑ j : Fin r, ∑ k : Fin r,
    (conj ((u^i.val)^j.val) * conj ((u^i.val)^k.val)) • monomial (j.val+k.val,0)

lemma peak_mem {r : ℕ} (u : ℂ) (i : Fin r) : peakPoly u i ∈ bidiskAlgebra := by
  apply Submodule.le_topologicalClosure AP
  exact AP.smul_mem _ (AP.sum_mem (fun j _ => AP.sum_mem (fun k _ =>
    AP.smul_mem _ (Submodule.subset_span ⟨_,rfl⟩))))

lemma peak_eval {r : ℕ} (u : ℂ) (i : Fin r) (x : Pair) :
    peakPoly u i x = ray u (fourier 1 x.1) i ^ 2 := by
  change ContinuousMap.evalCLM ℂ x (peakPoly u i) = _
  rw [peakPoly, map_smul, smul_eq_mul, ray, div_pow, div_eq_mul_inv, mul_comm,
    sq (∑ j : Fin r, fourier 1 x.1 ^ j.val * conj ((u ^ i.val) ^ j.val)), Finset.sum_mul_sum]
  congr 1
  simp_rw [map_sum, map_smul, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  change _ * monomial (j.val+k.val,0) x = _
  rw [mono_first, pow_add]
  ring

theorem makePeaks (r : ℕ) (hr : 0 < r) :
    ∃ (b : Fin r → A) (w : Fin r → Pair), peaks r b w := by
  let u := Complex.exp (2 * Real.pi * Complex.I / r)
  have hu : IsPrimitiveRoot u r := Complex.isPrimitiveRoot_exp r hr.ne'
  let w : Fin r → Pair := fun j => (↑((j.val : ℝ) / r), 0)
  have hw : ∀ j, fourier 1 (w j).1 = u^j.val := by
    intro j
    unfold w u
    rw [fourier_coe_apply, ← Complex.exp_nat_mul]
    push_cast
    congr 1
    ring
  refine ⟨fun i => ⟨peakPoly u i, peak_mem u i⟩, w, ?_, ?_⟩
  · intro i j
    change peakPoly u i (w j) = _
    rw [peak_eval, hw, ray_point hr hu]
    split_ifs <;> norm_num
  · intro x
    change (∑ i : Fin r, ‖peakPoly u i x‖) ≤ 1
    simp_rw [peak_eval, norm_pow]
    exact (ray_sum hr hu (show ‖fourier 1 x.1‖ = 1 by rw [fourier_one]; exact Circle.norm_coe _)).le

lemma lowerPair {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {r : ℕ}
    (x b : Fin r → E) (B : MultilinearMap ℂ (fun _ : Fin 2 => E) ℂ)
    (hB : ∀ m, ‖B m‖ ≤ 4 * ∏ j, ‖m j‖) :
    ‖∑ i, B ![x i,b i]‖ ≤
      4 * ‖∑ i, PiTensorProduct.tprodL ℂ (E := fun _ : Fin 2 => E) ![x i,b i]‖ := by
  let u := ∑ i, PiTensorProduct.tprodL ℂ (E := fun _ : Fin 2 => E) ![x i,b i]
  have hB' : ‖B.mkContinuous 4 hB‖ ≤ 4 :=
    B.mkContinuous_norm_le (C := 4) (by norm_num) hB
  have hu := PiTensorProduct.norm_eval_le_projectiveSeminorm (B.mkContinuous 4 hB) u
  have he : PiTensorProduct.lift B u = ∑ i, B ![x i,b i] := by
    unfold u
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    change PiTensorProduct.lift B
      ((PiTensorProduct.tprodL ℂ (E := fun _ : Fin 2 => E)).toMultilinearMap ![x i,b i]) = _
    rw [PiTensorProduct.tprodL_coe, PiTensorProduct.lift.tprod]
  rw [← he]
  exact hu.trans (mul_le_mul_of_nonneg_right hB' (norm_nonneg u))

theorem intrinsic (r : ℕ) (T : A →ₗ[ℂ] (Fin r → ℂ)) (x b : Fin r → A)
    (w : Fin r → Pair) (ht : ∀ f, ∑ i, ‖T f i‖ ≤ 4 * ‖f‖)
    (hx : ∀ i, ‖x i‖ ≤ 6 ∧ 1/2 ≤ (T (x i) i).re) (hb : peaks r b w) :
    (r : ℝ) / 8 ≤ ‖pairSum x b‖ := by
  let B : MultilinearMap ℂ (fun _ : Fin 2 => A) ℂ :=
    { toFun := fun m => ∑ i, T (m 0) i * (m 1 : Ambient) (w i)
      map_update_add' := by
        intro _ m j f g
        fin_cases j <;> simp [add_mul, mul_add, Finset.sum_add_distrib]
      map_update_smul' := by
        intro _ m j c f
        fin_cases j <;> simp [Finset.mul_sum, mul_assoc, mul_left_comm] }
  have hB : ∀ m, ‖B m‖ ≤ 4 * ∏ j, ‖m j‖ := by
    intro m
    change ‖∑ i, T (m 0) i * (m 1 : Ambient) (w i)‖ ≤ _
    rw [Fin.prod_univ_two, ← mul_assoc]
    refine (norm_sum_le _ _).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (ht (m 0)) (norm_nonneg (m 1)))
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
      (ContinuousMap.norm_coe_le_norm (m 1 : Ambient) (w i)) (norm_nonneg _))
  have hu' : ‖∑ i, B ![x i,b i]‖ ≤ 4 * ‖pairSum x b‖ := lowerPair x b B hB
  have he : (∑ i, B ![x i,b i]) = ∑ i, T (x i) i := by
    apply Finset.sum_congr rfl
    intro i _
    change (∑ j, T (x i) j * (b i : Ambient) (w j)) = _
    simp [hb.1]
  rw [he] at hu'
  have hh := (Complex.re_le_norm _).trans hu'
  rw [Complex.re_sum] at hh
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (hx i).2)
  simp at hsum
  linarith

section
open Complex

def pm (s : Bool) : ℂ := if s then 1 else -1

def small (t : ℝ) (s : Bool) : ℂ := (1 + pm s * I * t) / 2

def amp {r : ℕ} (v : Fin r → ℝ) (e : Fin r → Bool) : ℂ :=
  ∏ j, small (v j) (e j)

lemma ampSum {r : ℕ} (v : Fin r → ℝ) (i : Fin r) :
    ∑ e : Fin r → Bool, pm (e i) * amp v e = I * v i := by
  let f (j : Fin r) (s : Bool) := (if j = i then pm s else 1) * small (v j) s
  calc
    _ = ∑ e : Fin r → Bool, ∏ j, f j (e j) := by
      apply Finset.sum_congr rfl
      intro e _
      unfold f amp
      rw [Finset.prod_mul_distrib]
      simp
    _ = ∏ j, ∑ s, f j s := (Fintype.prod_sum (κ := fun _ => Bool) f).symm
    _ = ∑ s, f i s := by
      apply Fintype.prod_eq_single
      intro j hj
      simp [f, hj, small, pm]
      ring
    _ = _ := by
      simp [f, small, pm]
      ring

lemma smallBound (t : ℝ) (s : Bool) :
    ‖1 + pm s * I * t‖^2 = t^2 + 1 := by
  cases s <;> simp [pm, Complex.sq_norm, Complex.normSq_apply] <;> ring

lemma ampNorm {r : ℕ} (hr : 0 < r) (v : Fin r → ℝ) (e : Fin r → Bool)
    (hv : ∀ j, |v j| ≤ 6) :
    ‖amp (fun j => v j / (6 * Real.sqrt r)) e‖ ≤ 2 / 2^r := by
  let g (j : Fin r) := 1 + pm (e j) * I * ((v j / (6 * Real.sqrt r) : ℝ) : ℂ)
  have hr' : 0 < (r : ℝ) := by positivity
  have h : ∀ j, ‖g j‖^2 ≤ Real.exp (1/(r : ℝ)) := by
    intro j
    apply le_trans _ (Real.add_one_le_exp _)
    unfold g
    rw [smallBound, div_pow, mul_pow, Real.sq_sqrt hr'.le]
    have hq : v j ^ 2 ≤ 6^2 := sq_le_sq.mpr (by simpa using hv j)
    have hd : (6:ℝ)^2 / (6^2 * r) = 1/r := by field_simp
    gcongr ?_ + 1
    exact (div_le_div_of_nonneg_right hq (by positivity)).trans_eq hd
  have h' : ‖∏ j, g j‖^2 ≤ Real.exp 1 := by
    rw [Complex.norm_prod, ← Finset.prod_pow]
    refine (Finset.prod_le_prod (fun _ _ => by positivity) (fun j _ => h j)).trans_eq ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul,
      mul_div_cancel₀ _ hr'.ne']
  have hg : ‖∏ j, g j‖ ≤ 2 := by nlinarith [Real.exp_one_lt_three]
  unfold amp small
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    norm_div, norm_pow, Complex.norm_two]
  exact div_le_div_of_nonneg_right hg (by positivity)

def signLift {r : ℕ} (x : Fin r → A) (e : Fin r → Bool) : Ambient :=
  ⟨fun z => ((6 * Real.sqrt r : ℝ) : ℂ) *
    (amp (fun j => ((x j : Ambient) z).im / (6 * Real.sqrt r)) e -
      I * amp (fun j => ((x j : Ambient) z).re / (6 * Real.sqrt r)) e), by
    unfold amp small
    fun_prop⟩

lemma signLiftBound {r : ℕ} (hr : 0 < r) (x : Fin r → A) (e : Fin r → Bool)
    (hx : ∀ j, ‖x j‖ ≤ 6) :
    ‖signLift x e‖ ≤ 24 * Real.sqrt r / 2^r := by
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro z
  have h : ∀ j, ‖(x j : Ambient) z‖ ≤ 6 :=
    fun j => (ContinuousMap.norm_coe_le_norm _ _).trans (hx j)
  have hi := ampNorm hr (fun j => ((x j : Ambient) z).im) e
    (fun j => (abs_im_le_norm _).trans (h j))
  have hr₀ := ampNorm hr (fun j => ((x j : Ambient) z).re) e
    (fun j => (abs_re_le_norm _).trans (h j))
  change ‖((6 * Real.sqrt r : ℝ) : ℂ) * (_ - I * _)‖ ≤ _
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)).trans ?_
  rw [norm_mul, norm_I, one_mul]
  refine (mul_le_mul_of_nonneg_left (add_le_add hi hr₀) (by positivity)).trans_eq ?_
  ring

lemma signLiftRead {r : ℕ} (hr : 0 < r) (x : Fin r → A) (i : Fin r) :
    ∑ e : Fin r → Bool, pm (e i) • signLift x e = (x i : Ambient) := by
  ext1 z
  change ContinuousMap.evalCLM ℂ z (∑ e : Fin r → Bool, pm (e i) • signLift x e) = _
  rw [map_sum]
  let a := 6 * Real.sqrt r
  let v := fun j => ((x j : Ambient) z).im / a
  let u := fun j => ((x j : Ambient) z).re / a
  calc
    _ = (a : ℂ) * ((∑ e : Fin r → Bool, pm (e i) * amp v e) -
        I * ∑ e : Fin r → Bool, pm (e i) * amp u e) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e _
      rw [map_smul, smul_eq_mul]
      change pm (e i) * ((a : ℂ) * (amp v e - I * amp u e)) = _
      ring
    _ = _ := by
      rw [ampSum, ampSum]
      have ha : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (show 0 < a by unfold a; positivity).ne'
      dsimp [v, u]
      rw [Complex.ofReal_div, Complex.ofReal_div]
      field_simp
      linear_combination (re_add_im ((x i : Ambient) z)) - (((x i : Ambient) z).re : ℂ) * I_sq

end

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

def atom (x y : E) := PiTensorProduct.tprod ℂ (s := fun _ : Fin 2 => E) ![x,y]

lemma atomNorm (x y : E) : ‖atom x y‖ ≤ ‖x‖ * ‖y‖ := by
  have h := PiTensorProduct.projectiveSeminorm_tprod_le (𝕜 := ℂ)
    (E := fun _ : Fin 2 => E) ![x,y]
  rw [Fin.prod_univ_two] at h
  exact h

lemma atomMap (p : Submodule ℂ E) (x y : p) :
    PiTensorProduct.mapLIncl (fun _ : Fin 2 => p)
      (PiTensorProduct.tprodL ℂ (E := fun _ : Fin 2 => ↥p) ![x,y]) =
      atom (x : E) (y : E) := by
  change PiTensorProduct.mapLIncl (fun _ : Fin 2 => p)
    ((PiTensorProduct.tprodL ℂ (E := fun _ : Fin 2 => ↥p)).toMultilinearMap ![x,y]) = _
  rw [PiTensorProduct.tprodL_coe, PiTensorProduct.mapLIncl, PiTensorProduct.mapL_apply,
    PiTensorProduct.map_tprod, atom]
  apply congrArg (fun v : Fin 2 → E => PiTensorProduct.tprod ℂ (s := fun _ : Fin 2 => E) v)
  funext j
  fin_cases j <;> rfl

lemma atomLeft {ι : Type} [Fintype ι] (x : ι → E) (y : E) (a : ι → ℂ) :
    atom (∑ i, a i • x i) y = ∑ i, a i • atom (x i) y := by
  let B := PiTensorProduct.tprod ℂ (s := fun _ : Fin 2 => E)
  let L := B.toLinearMap ![0,y] 0
  have h (u : E) : atom u y = L u := by
    change B ![u,y] = B (Function.update ![0,y] 0 u)
    apply congrArg (fun v : Fin 2 → E => B v)
    funext i
    fin_cases i <;> simp
  simp_rw [h, map_sum, map_smul]

lemma atomRight {ι : Type} [Fintype ι] (x : E) (y : ι → E) (a : ι → ℂ) :
    atom x (∑ i, a i • y i) = ∑ i, a i • atom x (y i) := by
  let B := PiTensorProduct.tprod ℂ (s := fun _ : Fin 2 => E)
  let L := B.toLinearMap ![x,0] 1
  have h (u : E) : atom x u = L u := by
    change B ![x,u] = B (Function.update ![x,0] 1 u)
    apply congrArg (fun v : Fin 2 → E => B v)
    funext i
    fin_cases i <;> simp
  simp_rw [h, map_sum, map_smul]

lemma atomSign {r : ℕ} (x y : Fin r → E) (u : (Fin r → Bool) → E)
    (hx : ∀ i, ∑ e : Fin r → Bool, pm (e i) • u e = x i)
    (hu : ∀ e, ‖u e‖ ≤ 24 * Real.sqrt r / 2^r)
    (hy : ∀ e : Fin r → Bool, ‖∑ i, pm (e i) • y i‖ ≤ 1) :
    ‖∑ i, atom (x i) (y i)‖ ≤ 24 * Real.sqrt r := by
  have he : ∑ i, atom (x i) (y i) =
      ∑ e : Fin r → Bool, atom (u e) (∑ i, pm (e i) • y i) := by
    simp_rw [← hx, atomLeft, atomRight]
    rw [Finset.sum_comm]
  rw [he]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin r → Bool, 24 * Real.sqrt r / 2^r := by
      apply Finset.sum_le_sum
      intro e _
      exact (atomNorm _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (hy e)).trans (hu e))
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, nsmul_eq_mul]
      push_cast
      exact mul_div_cancel₀ _ (by positivity)
end

lemma signedPeaks {r : ℕ} {b : Fin r → A} {w : Fin r → Pair} (hb : peaks r b w)
    (e : Fin r → Bool) : ‖∑ i, pm (e i) • (b i : Ambient)‖ ≤ 1 := by
  apply (ContinuousMap.norm_le _ (by norm_num)).mpr
  intro z
  change ‖ContinuousMap.evalCLM ℂ z (∑ i, pm (e i) • (b i : Ambient))‖ ≤ 1
  rw [map_sum]
  refine (norm_sum_le _ _).trans (le_trans ?_ (hb.2 z))
  apply Finset.sum_le_sum
  intro i _
  rw [map_smul, norm_smul]
  have h : ‖pm (e i)‖ = 1 := by unfold pm; split <;> simp
  rw [h, one_mul]
  exact le_rfl

theorem ambientBound (r : ℕ) (hr : 0 < r) (x b : Fin r → A)
    (w : Fin r → Pair) (hx : ∀ i, ‖x i‖ ≤ 6) (hb : peaks r b w) :
    ‖PiTensorProduct.mapLIncl (fun _ : Fin 2 => bidiskAlgebra) (pairSum x b)‖ ≤
      24 * Real.sqrt r := by
  unfold pairSum
  rw [map_sum]
  simp_rw [atomMap]
  exact atomSign (fun i => (x i : Ambient)) (fun i => (b i : Ambient)) (signLift x)
    (signLiftRead hr x) (fun e => signLiftBound hr x e hx) (signedPeaks hb)

end TorusTest

open TorusTest

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_258717.main) := by
  rintro ⟨C,hC⟩
  obtain ⟨r,hr⟩ := exists_nat_gt ((192 * max C 0)^2)
  have hr0 : 0 < (r : ℝ) := by nlinarith
  have hpos : 0 < r := by exact_mod_cast hr0
  obtain ⟨T,x,ht,hx⟩ := strong r hpos
  obtain ⟨b,w,hb⟩ := makePeaks r hpos
  have hu := intrinsic r T x b w ht hx hb
  have ha := ambientBound r hpos x b w (fun i => (hx i).1) hb
  have hk : (r : ℝ)/8 ≤ max C 0 * (24 * Real.sqrt r) := by
    refine hu.trans ((hC _).trans ?_)
    exact mul_le_mul (le_max_left _ _) ha (norm_nonneg _) (le_max_right _ _)
  have hs := (Real.lt_sqrt (show 0 ≤ 192 * max C 0 by positivity)).2 hr
  have hsq := Real.sq_sqrt hr0.le
  nlinarith [mul_pos (sub_pos.mpr hs) (show 0 < Real.sqrt r by positivity)]

end
