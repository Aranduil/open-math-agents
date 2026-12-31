import OMAStatements.S_arxiv_2301_06347_c2
import Mathlib

/-!
# Proof: the normalizer chain in the Sylow p-subgroup of Sym(p ^ n) and the idealizer chain, p odd

A map on words over `ZMod p` is written `x_i -> x_i + e_i(x)`, where `e_i` is a polynomial with exponents at most
`p - 1`. The monomial `x^I` has the degree `deg I` and the weight `wt I`, in which the letter `j` (counted from 1)
counts `j`. `G p n s` is the set of the maps for which `e_i` uses only letters before `i` and only monomials of degree at
most one or with `wt I + s <= i`.

1. Reduced polynomials are a basis of the functions on words (`expand`, `coef_mono`, from the Vandermonde matrix), and
   the reduction `x^p = x` lowers weights. So `G p n s` is a group (`compU`), and it normalizes `G p n (s + 1)`, since the
   difference `f(e x) - f(x)` loses at least one unit of weight (`compD`, `le_norm`).
2. Let `h` in `Sigma` normalize `G p n (s + 1)`, with `s + 2 <= n`. Its part at `i < n` is read off from the conjugate of
   `x_(i+1) -> x_(i+1) + x_i` (`low`). For its last part take a coefficient at a forbidden `x^I` of largest weight. One of
   the changes `x_b -> x_b + x_(b-1)` and `x_1 -> x_1 + 1` moves it, times `I b`, to a forbidden monomial one step below
   (`pick`, `coef_step`, `top`). So `h` is in `G p n s` (`norm_eq`), and `N_k = G p n (n - 1 - k)` (`chain_eq`).
3. The same weights describe the idealizers (`ML`, `ideal_ML`, `lieChain_eq`). There the bracket with a single basis
   element reads off one coefficient (`read_step`).
4. In both chains the monomials that are new at step `k` correspond to the partitions of `1, ..., k + 1` into at least two
   parts, each repeated at most `p - 1` times (`card_t`, `card_step`, `sum_t`).

The description of the terms by weights is from arXiv:2301.06347, Definition 2.6, and arXiv:2504.05256, Section 6.
-/

namespace OMA.P_arxiv_2301_06347_c2

open Finset OMA.S_arxiv_2301_06347_c2

variable {p n : ℕ}

abbrev Fn (p n : ℕ) := Word p n → ZMod p
/-- exponents of the reduced monomials -/
abbrev Ex (p n : ℕ) := Fin n → Fin p

/-- the monomial with the exponents `e` -/
def mN (e : Fin n → ℕ) : Fn p n := fun x => ∏ i, x i ^ e i
def mono (L : Ex p n) : Fn p n := mN fun i => (L i).val
def wtN (e : Fin n → ℕ) : ℕ := ∑ i, (i.val + 1) * e i
def degN (e : Fin n → ℕ) : ℕ := ∑ i, e i
def wt (L : Ex p n) : ℕ := wtN fun i => (L i).val
def deg (L : Ex p n) : ℕ := degN fun i => (L i).val

variable [hp : Fact p.Prime]

theorem two_le_p : 2 ≤ p := hp.out.two_le

noncomputable def Vd (p : ℕ) [Fact p.Prime] : Matrix (ZMod p) (Fin p) (ZMod p) := fun y b => y ^ b.val

theorem exists_dual : ∃ c : Fin p → ZMod p → ZMod p,
    (∀ a b : Fin p, ∑ y, y ^ b.val * c a y = if a = b then 1 else 0) ∧
    (∀ x y : ZMod p, ∑ a : Fin p, c a y * x ^ a.val = if x = y then 1 else 0) := by
  classical
  let e : Fin p ≃ ZMod p := Fintype.equivOfCardEq (by rw [Fintype.card_fin, ZMod.card])
  let M : Matrix (Fin p) (Fin p) (ZMod p) := Matrix.vandermonde e
  have hM : IsUnit M.det := by
    rw [isUnit_iff_ne_zero]
    exact Matrix.det_vandermonde_ne_zero_iff.2 e.injective
  refine ⟨fun a y => M⁻¹ a (e.symm y), fun a b => ?_, fun x y => ?_⟩
  · have h := congrFun (congrFun (Matrix.nonsing_inv_mul M hM) a) b
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    rw [← h, ← e.sum_comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    change e i ^ b.val * M⁻¹ a (e.symm (e i)) = _
    rw [e.symm_apply_apply, mul_comm]
    rfl
  · have h := congrFun (congrFun (Matrix.mul_nonsing_inv M hM) (e.symm x)) (e.symm y)
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    rw [if_congr (e.symm.injective.eq_iff.symm : x = y ↔ _) rfl rfl, ← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    change _ = (e (e.symm x)) ^ i.val * _
    rw [e.apply_symm_apply, mul_comm]

noncomputable def cc : Fin p → ZMod p → ZMod p := exists_dual.choose
theorem cc1 (a b : Fin p) : ∑ y, y ^ b.val * cc a y = if a = b then 1 else 0 :=
  exists_dual.choose_spec.1 a b
theorem cc2 (x y : ZMod p) : ∑ a : Fin p, cc a y * x ^ a.val = if x = y then 1 else 0 :=
  exists_dual.choose_spec.2 x y

noncomputable def coef (L : Ex p n) : Fn p n →ₗ[ZMod p] ZMod p where
  toFun f := ∑ y : Word p n, f y * ∏ i, cc (L i) (y i)
  map_add' f g := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' c f := by simp [mul_assoc, Finset.mul_sum]

theorem coef_apply (L : Ex p n) (f : Fn p n) :
    coef L f = ∑ y : Word p n, f y * ∏ i, cc (L i) (y i) := rfl

theorem prod_ite (n : ℕ) {A : Type} [DecidableEq A] (a b : Fin n → A) :
    (∏ i, if a i = b i then (1 : ZMod p) else 0) = if a = b then 1 else 0 := by
  by_cases h : a = b
  · rw [if_pos h]; exact Finset.prod_eq_one fun i _ => if_pos (congrFun h i)
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    rw [if_neg h]; exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

theorem coef_mono (L K : Ex p n) : coef L (mono K) = if L = K then 1 else 0 := by
  rw [coef_apply, ← prod_ite n L K]
  simp only [← cc1]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.prod_mul_distrib]; rfl

theorem expand (f : Fn p n) : f = ∑ L, coef L f • mono L := by
  ext x
  rw [Finset.sum_apply]
  have : ∀ L : Ex p n, (coef L f • mono L) x = ∑ y : Word p n, f y * ∏ i, (cc (L i) (y i) * x i ^ (L i).val) := by
    intro L
    rw [Pi.smul_apply, smul_eq_mul, coef_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.prod_mul_distrib, mul_assoc]; rfl
  simp only [this]
  rw [Finset.sum_comm]
  have h2 : ∀ y : Word p n, ∑ L : Ex p n, f y * ∏ i, (cc (L i) (y i) * x i ^ (L i).val)
      = if x = y then f y else 0 := by
    intro y
    rw [← Finset.mul_sum]
    have := Finset.prod_univ_sum (fun _ : Fin n => (univ : Finset (Fin p)))
      (fun i a => cc a (y i) * x i ^ a.val)
    rw [Fintype.piFinset_univ] at this
    rw [← this]
    simp only [cc2]
    rw [prod_ite]
    split_ifs <;> simp
  simp only [h2]
  simp

def U (P : Ex p n → Prop) : Submodule (ZMod p) (Fn p n) where
  carrier := {f | ∀ I, ¬ P I → coef I f = 0}
  zero_mem' := fun I _ => map_zero _
  add_mem' := fun {f g} hf hg I h => by rw [map_add, hf I h, hg I h, add_zero]
  smul_mem' := fun c f hf I h => by rw [map_smul, hf I h, smul_zero]

theorem mono_mem {P : Ex p n → Prop} {I : Ex p n} (h : P I) : mono I ∈ U P := by
  intro J hJ
  rw [coef_mono, if_neg]
  rintro rfl
  exact hJ h

theorem U_mono {P Q : Ex p n → Prop} (h : ∀ I, P I → Q I) {f : Fn p n} (hf : f ∈ U P) :
    f ∈ U Q := fun I hI => hf I fun k => hI (h I k)

theorem U_and {P Q R : Ex p n → Prop} (h : ∀ I, P I → Q I → R I) {f : Fn p n}
    (hf : f ∈ U P) (hg : f ∈ U Q) : f ∈ U R := by
  intro I hI
  by_cases hP : P I
  · exact hg I fun k => hI (h I hP k)
  · exact hf I hP

theorem U_map {P Q : Ex p n → Prop} (L : Fn p n →ₗ[ZMod p] Fn p n)
    (h : ∀ I, P I → L (mono I) ∈ U Q) {f : Fn p n} (hf : f ∈ U P) : L f ∈ U Q := by
  rw [expand f, map_sum]
  refine Submodule.sum_mem _ fun I _ => ?_
  rw [map_smul]
  by_cases hP : P I
  · exact Submodule.smul_mem _ _ (h I hP)
  · rw [hf I hP, zero_smul]; exact Submodule.zero_mem _

/-- the exponent of the reduced power -/
def red (e : ℕ) : Fin p :=
  if h : e < p then ⟨e, h⟩ else ⟨(e - 1) % (p - 1) + 1, by
    have := two_le_p (p := p)
    have := Nat.mod_lt (e - 1) (show 0 < p - 1 by omega)
    omega⟩

theorem red_of_lt {e : ℕ} (h : e < p) : (red e : Fin p).val = e := by rw [red, dif_pos h]

theorem red_le (e : ℕ) : (red e : Fin p).val ≤ e := by
  unfold red
  split_ifs with h
  · exact le_rfl
  · have := two_le_p (p := p)
    have := Nat.mod_le (e - 1) (p - 1)
    change (e - 1) % (p - 1) + 1 ≤ e
    omega

theorem pow_red (x : ZMod p) (e : ℕ) : x ^ (red e : Fin p).val = x ^ e := by
  unfold red
  split_ifs with h
  · rfl
  · have h2 := two_le_p (p := p)
    change x ^ ((e - 1) % (p - 1) + 1) = x ^ e
    by_cases hx : x = 0
    · rw [hx, zero_pow (Nat.succ_ne_zero _), zero_pow (by omega)]
    · rw [pow_succ, ← pow_eq_pow_mod (e - 1) (ZMod.pow_card_sub_one_eq_one hx), ← pow_succ,
        Nat.sub_add_cancel (by omega)]

theorem mN_red (e : Fin n → ℕ) : (mN e : Fn p n) = mono fun i => red (e i) := by
  ext x
  exact Finset.prod_congr rfl fun i _ => (pow_red _ _).symm

theorem wtN_mono {e f : Fin n → ℕ} (h : ∀ i, e i ≤ f i) : wtN e ≤ wtN f :=
  Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (h i)

theorem wtN_eq {e f : Fin n → ℕ} (h : ∀ i, e i ≤ f i) (hw : wtN f ≤ wtN e) : e = f := by
  ext i
  have h1 := (Finset.sum_eq_sum_iff_of_le (s := univ) (f := fun i : Fin n => (i.val + 1) * e i)
    (g := fun i => (i.val + 1) * f i) fun i _ => Nat.mul_le_mul_left _ (h i)).1
    (le_antisymm (wtN_mono h) hw) i (Finset.mem_univ i)
  exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos _) h1

theorem degN_mono {e f : Fin n → ℕ} (h : ∀ i, e i ≤ f i) : degN e ≤ degN f :=
  Finset.sum_le_sum fun i _ => h i

theorem mN_mul (e f : Fin n → ℕ) : (mN e * mN f : Fn p n) = mN fun i => e i + f i := by
  ext x
  change (∏ i, x i ^ e i) * (∏ i, x i ^ f i) = _
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => (pow_add _ _ _).symm

theorem U_mul {P Q R : Ex p n → Prop}
    (h : ∀ I J, P I → Q J → R fun i => red ((I i).val + (J i).val)) {f g : Fn p n}
    (hf : f ∈ U P) (hg : g ∈ U Q) : f * g ∈ U R := by
  refine U_map (P := P) (LinearMap.mulRight (ZMod p) g) (fun I hI => ?_) hf
  refine U_map (P := Q) (LinearMap.mulLeft (ZMod p) (mono I)) (fun J hJ => ?_) hg
  rw [LinearMap.mulLeft_apply, mono, mono, mN_mul, mN_red]
  exact mono_mem (h I J hI hJ)

theorem wtN_add (e f : Fin n → ℕ) : (wtN fun i => e i + f i) = wtN e + wtN f := by
  unfold wtN; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => mul_add _ _ _

theorem degN_add (e f : Fin n → ℕ) : (degN fun i => e i + f i) = degN e + degN f := by
  unfold degN; rw [← Finset.sum_add_distrib]

/-- functions of weight at most `d - c` -/
abbrev FS (p n c d : ℕ) [Fact p.Prime] := U (fun I : Ex p n => wt I + c ≤ d)

theorem FS_mul {c d a : ℕ} {f g : Fn p n} (hf : f ∈ FS p n 0 a) (hg : g ∈ FS p n c d) :
    f * g ∈ FS p n c (a + d) := by
  refine U_mul (fun I J hI hJ => ?_) hf hg
  have h1 : wt (fun i => red ((I i).val + (J i).val) : Ex p n) ≤ wt I + wt J := by
    refine (wtN_mono fun i => red_le _).trans (wtN_add _ _).le
  omega

def X (j : Fin n) : Fn p n := fun x => x j

/-- unit vector -/
def un (j : Fin n) : Fin n → ℕ := fun i => if i = j then 1 else 0

theorem un_lt (j i : Fin n) : un j i < p := by
  have := two_le_p (p := p)
  unfold un; split_ifs <;> omega

def unE (j : Fin n) : Ex p n := fun i => ⟨un j i, un_lt j i⟩

theorem mN_un (j : Fin n) : (mN (un j) : Fn p n) = X j := by
  ext x
  change ∏ i, x i ^ (un j i) = x j
  rw [Finset.prod_eq_single j]
  · simp [un]
  · intro b _ hb; simp [un, hb]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem X_eq (j : Fin n) : (X j : Fn p n) = mono (unE j) := (mN_un j).symm

theorem wtN_un (j : Fin n) : wtN (un j) = j.val + 1 := by
  simp [wtN, un]

theorem degN_un (j : Fin n) : degN (un j) = 1 := by
  simp [degN, un]

theorem X_FS (j : Fin n) : (X j : Fn p n) ∈ FS p n 0 (j.val + 1) := by
  rw [X_eq]; exact mono_mem (wtN_un j).le

def zE : Ex p n := fun _ => red 0

theorem zE_val (i : Fin n) : ((zE : Ex p n) i).val = 0 :=
  red_of_lt (by have := two_le_p (p := p); omega)

theorem mono_zE : (mono zE : Fn p n) = 1 := by
  ext x; simp [mono, mN, zE_val]

theorem wt_zE : wt (zE : Ex p n) = 0 := by simp [wt, wtN, zE_val]
theorem deg_zE : deg (zE : Ex p n) = 0 := by simp [deg, degN, zE_val]

/-- only letters before `i` -/
def lt (i : Fin n) (I : Ex p n) : Prop := ∀ j, (I j).val ≠ 0 → j < i

theorem lt_mul {i : Fin n} {f g : Fn p n} (hf : f ∈ U (lt i)) (hg : g ∈ U (lt i)) : f * g ∈ U (lt i) := by
  refine U_mul (fun I J hI hJ j hj => ?_) hf hg
  by_cases h : (I j).val = 0
  · refine hJ j fun k => hj ?_
    have := red_le (p := p) ((I j).val + (J j).val)
    change (red ((I j).val + (J j).val) : Fin p).val = 0
    omega
  · exact hI j h

theorem one_mem_lt (i : Fin n) : (1 : Fn p n) ∈ U (lt i) := by
  rw [← mono_zE]; exact mono_mem fun j hj => absurd (zE_val j) hj

theorem prod_lt {i : Fin n} (F : Fin n → Fn p n) (h : ∀ j, F j ∈ U (lt i)) : ∏ j, F j ∈ U (lt i) :=
  Finset.prod_induction F (· ∈ U (lt i)) (fun _ _ => lt_mul) (one_mem_lt i) fun j _ => h j

theorem pow_lt {i : Fin n} {f : Fn p n} (h : f ∈ U (lt i)) (m : ℕ) : f ^ m ∈ U (lt i) := by
  induction m with
  | zero => rw [pow_zero]; exact one_mem_lt i
  | succ m ih => rw [pow_succ]; exact lt_mul ih h

theorem one_FS : (1 : Fn p n) ∈ FS p n 0 0 := by
  rw [← mono_zE]; exact mono_mem (by rw [wt_zE])

theorem pow_FS {f : Fn p n} {w : ℕ} (h : f ∈ FS p n 0 w) (m : ℕ) : f ^ m ∈ FS p n 0 (w * m) := by
  induction m with
  | zero => rw [pow_zero, mul_zero]; exact one_FS
  | succ m ih => rw [pow_succ, mul_add, mul_one]; exact FS_mul ih h

theorem pow_FS1 {f g : Fn p n} {w : ℕ} (hf : f ∈ FS p n 0 w) (hg : g ∈ FS p n 0 w)
    (h : f - g ∈ FS p n 1 w) (m : ℕ) : f ^ m - g ^ m ∈ FS p n 1 (w * m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have e : f ^ (m + 1) - g ^ (m + 1) = f ^ m * (f - g) + g * (f ^ m - g ^ m) := by ring
    rw [e, mul_add, mul_one]
    refine Submodule.add_mem _ (FS_mul (pow_FS hf m) h) ?_
    rw [add_comm]; exact FS_mul hg ih

theorem prod_FS (S : Finset (Fin n)) (F : Fin n → Fn p n) (w : Fin n → ℕ) (h : ∀ j ∈ S, F j ∈ FS p n 0 (w j)) :
    ∏ j ∈ S, F j ∈ FS p n 0 (∑ j ∈ S, w j) := by
  induction S using Finset.induction_on with
  | empty => exact one_FS
  | insert j I hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact FS_mul (h j (Finset.mem_insert_self _ _)) (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

theorem prod_FS1 (S : Finset (Fin n)) (F H : Fin n → Fn p n) (w : Fin n → ℕ)
    (h : ∀ j ∈ S, F j ∈ FS p n 0 (w j)) (h' : ∀ j ∈ S, H j ∈ FS p n 0 (w j))
    (hd : ∀ j ∈ S, F j - H j ∈ FS p n 1 (w j)) :
    ∏ j ∈ S, F j - ∏ j ∈ S, H j ∈ FS p n 1 (∑ j ∈ S, w j) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert j I hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.sum_insert hj]
    have e : F j * ∏ k ∈ I, F k - H j * ∏ k ∈ I, H k
        = F j * (∏ k ∈ I, F k - ∏ k ∈ I, H k) + (∏ k ∈ I, H k) * (F j - H j) := by ring
    rw [e]
    refine Submodule.add_mem _ (FS_mul (h j (Finset.mem_insert_self _ _))
      (ih (fun k hk => h k (Finset.mem_insert_of_mem hk)) (fun k hk => h' k (Finset.mem_insert_of_mem hk))
        fun k hk => hd k (Finset.mem_insert_of_mem hk))) ?_
    rw [add_comm (w j)]
    exact FS_mul (prod_FS I H w fun k hk => h' k (Finset.mem_insert_of_mem hk)) (hd j (Finset.mem_insert_self _ _))

def part (e : Word p n → Word p n) (i : Fin n) : Fn p n := fun x => e x i - x i

theorem part_eq (e : Word p n → Word p n) (i : Fin n) (x : Word p n) : e x i = x i + part e i x :=
  (add_sub_cancel _ _).symm

/-- the monomials allowed in letter `i` -/
def P (s : ℕ) (i : Fin n) (I : Ex p n) : Prop :=
  lt i I ∧ (deg I ≤ 1 ∨ wt I + s ≤ i.val + 1)

theorem mono_comp (I : Ex p n) (e : Word p n → Word p n) :
    (fun x => mono I (e x)) = ∏ j, (X j + part e j) ^ (I j).val := by
  ext x
  rw [Finset.prod_apply]
  change ∏ j, e x j ^ (I j).val = ∏ j, (x j + part e j x) ^ (I j).val
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [part_eq e j x]

theorem mono_X (I : Ex p n) : mono I = ∏ j, (X j : Fn p n) ^ (I j).val := by
  ext x; rw [Finset.prod_apply]; rfl

theorem P_lt {s : ℕ} {i : Fin n} {f : Fn p n} (h : f ∈ U (P s i)) : f ∈ U (lt i) :=
  U_mono (fun _ h => h.1) h

theorem lt_up {i j : Fin n} (h : j < i) {f : Fn p n} (hf : f ∈ U (lt j)) : f ∈ U (lt i) :=
  U_mono (fun _ hI k hk => (hI k hk).trans h) hf

theorem un_lt' {i j : Fin n} (h : j < i) : lt i (unE j : Ex p n) := by
  intro k hk
  have : k = j := by
    by_contra c
    exact hk (if_neg c)
  rw [this]; exact h

theorem X_lt {i j : Fin n} (h : j < i) : (X j : Fn p n) ∈ U (lt i) := by
  rw [X_eq]; exact mono_mem (un_lt' h)

theorem card1 {I : Ex p n} (h : deg I ≤ 1) : I = zE ∨ ∃ j, I = unE j := by
  by_cases h0 : ∀ i, (I i).val = 0
  · exact Or.inl (funext fun i => Fin.ext ((h0 i).trans (zE_val i).symm))
  · push Not at h0
    obtain ⟨j, hj⟩ := h0
    refine Or.inr ⟨j, funext fun i => Fin.ext ?_⟩
    have h1 : ∀ i, un j i ≤ (I i).val := fun i => by
      unfold un; split_ifs with hi
      · subst hi; omega
      · exact Nat.zero_le _
    have h2 := (Finset.sum_eq_sum_iff_of_le (s := univ) (f := un j) (g := fun i => (I i).val)
      fun i _ => h1 i).1 (le_antisymm (Finset.sum_le_sum fun i _ => h1 i) (h.trans (degN_un j).ge)) i
        (Finset.mem_univ i)
    exact h2.symm

theorem wt_card1 {j : Fin n} {I : Ex p n} (hl : lt j I) (hc : deg I ≤ 1) :
    wt I + 1 ≤ j.val + 1 := by
  rcases card1 hc with rfl | ⟨a, rfl⟩
  · rw [wt_zE]; omega
  · have : a.val < j.val := hl a (by simp [unE, un])
    have h2 : wt (unE a : Ex p n) = a.val + 1 := wtN_un a
    omega

theorem P_FS0 {s : ℕ} {j : Fin n} {f : Fn p n} (h : f ∈ U (P s j)) : f ∈ FS p n 0 (j.val + 1) := by
  refine U_mono (fun I hI => ?_) h
  rcases hI.2 with h1 | h1
  · have := wt_card1 hI.1 h1; omega
  · omega

theorem P_FS1 {s : ℕ} {j : Fin n} {f : Fn p n} (h : f ∈ U (P (s + 1) j)) : f ∈ FS p n 1 (j.val + 1) := by
  refine U_mono (fun I hI => ?_) h
  rcases hI.2 with h1 | h1
  · exact wt_card1 hI.1 h1
  · omega

theorem P_up {s s' : ℕ} {i j : Fin n} (h : j < i) (hs : s' ≤ s + 1) {f : Fn p n}
    (hf : f ∈ U (P s j)) : f ∈ U (P s' i) := by
  refine U_mono (fun I hI => ⟨fun k hk => (hI.1 k hk).trans h, hI.2.imp id fun h1 => ?_⟩) hf
  have : j.val < i.val := h
  omega

theorem mono_un (j : Fin n) : (mono (unE j) : Fn p n) = X j := (X_eq j).symm

theorem un_comp (j : Fin n) (e : Word p n → Word p n) :
    (fun x => mono (unE j) (e x)) = X j + part e j := by
  ext x
  rw [mono_un]
  exact part_eq e j x

theorem pow_part_lt {s : ℕ} {i : Fin n} {I : Ex p n} (hI : lt i I) (e : Word p n → Word p n)
    (he : ∀ j < i, part e j ∈ U (P s j)) (j : Fin n) : (X j + part e j) ^ (I j).val ∈ U (lt i) := by
  by_cases h : (I j).val = 0
  · rw [h, pow_zero]; exact one_mem_lt i
  · exact pow_lt (Submodule.add_mem _ (X_lt (hI j h)) (lt_up (hI j h) (P_lt (he j (hI j h))))) _

theorem pow_part_FS {s : ℕ} {i : Fin n} {I : Ex p n} (hI : lt i I) (e : Word p n → Word p n)
    (he : ∀ j < i, part e j ∈ U (P s j)) (j : Fin n) :
    (X j + part e j) ^ (I j).val ∈ FS p n 0 ((j.val + 1) * (I j).val) := by
  by_cases h : (I j).val = 0
  · rw [h, pow_zero, mul_zero]; exact one_FS
  · exact pow_FS (Submodule.add_mem _ (X_FS j) (P_FS0 (he j (hI j h)))) _

theorem compU {s s' : ℕ} {i : Fin n} (hs : s' ≤ s + 1) (e : Word p n → Word p n)
    (he : ∀ j < i, part e j ∈ U (P s j)) {f : Fn p n} (hf : f ∈ U (P s' i)) :
    (fun x => f (e x)) ∈ U (P s' i) := by
  refine U_map (P := P s' i) (LinearMap.funLeft (ZMod p) (ZMod p) e) (fun I hI => ?_) hf
  change (fun x => mono I (e x)) ∈ _
  rcases hI.2 with hc | hw
  · rcases card1 hc with rfl | ⟨j, rfl⟩
    · have : (fun x => mono zE (e x)) = (mono zE : Fn p n) := by rw [mono_zE]; rfl
      rw [this]; exact mono_mem hI
    · rw [un_comp]
      refine Submodule.add_mem _ (by rw [X_eq]; exact mono_mem hI) ?_
      have hj := hI.1 j (by simp [unE, un])
      exact P_up hj hs (he j hj)
  · rw [mono_comp]
    refine U_and (P := lt i) (Q := fun J => wt J + 0 ≤ wt I) (fun J h1 h2 => ⟨h1, Or.inr (by omega)⟩) ?_ ?_
    · exact prod_lt _ fun j => pow_part_lt hI.1 e he j
    · exact prod_FS univ _ _ fun j _ => pow_part_FS hI.1 e he j

theorem compD {s : ℕ} {i : Fin n} (e : Word p n → Word p n)
    (he : ∀ j < i, part e j ∈ U (P (s + 1) j)) {f : Fn p n} (hf : f ∈ U (P s i)) :
    (fun x => f (e x) - f x) ∈ U (P (s + 1) i) := by
  refine U_map (P := P s i) (LinearMap.funLeft (ZMod p) (ZMod p) e - LinearMap.id) (fun I hI => ?_) hf
  change (fun x => mono I (e x)) - mono I ∈ _
  rcases hI.2 with hc | hw
  · rcases card1 hc with rfl | ⟨j, rfl⟩
    · have : (fun x => mono zE (e x)) = (mono zE : Fn p n) := by rw [mono_zE]; rfl
      rw [this, sub_self]; exact Submodule.zero_mem _
    · rw [un_comp, mono_un, add_sub_cancel_left]
      have hj := hI.1 j (by simp [unE, un])
      exact P_up hj (by omega) (he j hj)
  · rw [mono_comp]
    refine U_and (P := lt i) (Q := fun J => wt J + 1 ≤ wt I) (fun J h1 h2 => ⟨h1, Or.inr (by omega)⟩) ?_ ?_
    · exact Submodule.sub_mem _ (prod_lt _ fun j => pow_part_lt hI.1 e he j) (mono_mem hI.1)
    · rw [mono_X]
      refine prod_FS1 univ _ _ _ (fun j _ => pow_part_FS hI.1 e he j) (fun j _ => pow_FS (X_FS j) _) fun j _ => ?_
      by_cases h : (I j).val = 0
      · rw [h, pow_zero, pow_zero, sub_self]; exact Submodule.zero_mem _
      · refine pow_FS1 (Submodule.add_mem _ (X_FS j) (P_FS0 (he j (hI.1 j h)))) (X_FS j) ?_ _
        rw [add_sub_cancel_left]; exact P_FS1 (he j (hI.1 j h))

/-- The groups that make up the chain. -/
def Gm (p n s : ℕ) [Fact p.Prime] : Submonoid (Equiv.Perm (Word p n)) where
  carrier := {e | ∀ i, part e i ∈ U (P s i)}
  one_mem' := by
    intro i
    have : part (1 : Equiv.Perm (Word p n)) i = 0 := by
      ext x; exact sub_self (x i)
    rw [this]; exact Submodule.zero_mem _
  mul_mem' := by
    intro a b ha hb i
    have : part (a * b : Equiv.Perm (Word p n)) i = (fun x => part a i (b x)) + part b i := by
      ext x
      exact (sub_add_sub_cancel (a (b x) i) (b x i) (x i)).symm
    rw [this]
    exact Submodule.add_mem _ (compU (by omega) b (fun j _ => hb j) (ha i)) (hb i)

def G (p n s : ℕ) [Fact p.Prime] : Subgroup (Equiv.Perm (Word p n)) :=
  { Gm p n s with
    inv_mem' := by
      intro x hx
      change x⁻¹ ∈ Gm p n s
      rw [inv_eq_of_mul_eq_one_left (a := x ^ (orderOf x - 1)) (b := x)
        (by rw [← pow_succ, Nat.sub_add_cancel (orderOf_pos x), pow_orderOf_eq_one])]
      exact Submonoid.pow_mem _ hx _ }

theorem G_conj {s : ℕ} {h g : Equiv.Perm (Word p n)} (hh : h ∈ G p n s) (hg : g ∈ G p n (s + 1)) :
    h * g * h⁻¹ ∈ G p n (s + 1) := by
  intro i
  have hi := (G p n s).inv_mem hh
  have : part (h * g * h⁻¹ : Equiv.Perm (Word p n)) i
      = fun y => (part g i + fun x => part h i (g x) - part h i x) (h⁻¹ y) := by
    ext y
    have hy : y = h (h⁻¹ y) := (h.apply_symm_apply y).symm
    change h (g (h⁻¹ y)) i - y i = (g (h⁻¹ y) i - (h⁻¹ y) i) +
      ((h (g (h⁻¹ y)) i - g (h⁻¹ y) i) - (h (h⁻¹ y) i - (h⁻¹ y) i))
    rw [← hy]; ring
  rw [this]
  exact compU le_rfl _ (fun j _ => hi j) (Submodule.add_mem _ (hg i) (compD g (fun j _ => hg j) (hh i)))

theorem G_le (s : ℕ) : G p n (s + 1) ≤ G p n s := fun _ h i =>
  U_mono (fun _ hI => ⟨hI.1, hI.2.imp id fun h => by omega⟩) (h i)

theorem le_norm (s : ℕ) : G p n s ≤ Subgroup.normalizer (G p n (s + 1) : Set (Equiv.Perm (Word p n))) := by
  intro h hh
  rw [Subgroup.mem_normalizer_iff]
  intro g
  refine ⟨fun hg => G_conj hh hg, fun hg => ?_⟩
  have := G_conj ((G p n s).inv_mem hh) hg
  rwa [inv_inv, show h⁻¹ * (h * g * h⁻¹) * h = g by group] at this

/-- `f` depends only on the letters before `i` -/
theorem lt_iff {i : Fin n} {f : Fn p n} :
    f ∈ U (lt i) ↔ ∀ x y : Word p n, (∀ j < i, x j = y j) → f x = f y := by
  constructor
  · intro h x y hxy
    rw [expand f, Finset.sum_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun I _ => ?_
    by_cases hI : lt i I
    · rw [Pi.smul_apply, Pi.smul_apply]
      congr 1
      change ∏ j, x j ^ (I j).val = ∏ j, y j ^ (I j).val
      refine Finset.prod_congr rfl fun j _ => ?_
      by_cases h0 : (I j).val = 0
      · simp only [h0, pow_zero]
      · simp only [hxy j (hI j h0)]
    · rw [h I hI, zero_smul]; rfl
  · intro h
    let e : Word p n → Word p n := fun x j => if j < i then x j else 0
    have h1 : f = fun x => f (e x) := by
      ext x
      exact h x (e x) fun j hj => (if_pos hj).symm
    rw [h1]
    refine U_map (P := fun _ => True) (LinearMap.funLeft (ZMod p) (ZMod p) e) (fun I _ => ?_)
      (fun I hI => absurd trivial hI)
    change (fun x => mono I (e x)) ∈ _
    by_cases hI : lt i I
    · have : (fun x => mono I (e x)) = (mono I : Fn p n) := by
        ext x
        change ∏ j, e x j ^ (I j).val = ∏ j, x j ^ (I j).val
        refine Finset.prod_congr rfl fun j _ => ?_
        by_cases h0 : (I j).val = 0
        · simp only [h0, pow_zero]
        · simp only [e, if_pos (hI j h0)]
      rw [this]; exact mono_mem hI
    · unfold lt at hI; push Not at hI
      obtain ⟨j, hj, hij⟩ := hI
      have : (fun x => mono I (e x)) = (0 : Fn p n) := by
        ext x
        refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
        change (if j < i then x j else 0) ^ (I j).val = 0
        rw [if_neg (not_lt.2 hij), zero_pow hj]
      rw [this]; exact Submodule.zero_mem _

/-- triangular maps -/
def Tri (e : Word p n → Word p n) : Prop := ∀ i, part e i ∈ U (lt i)

theorem Tri_sylow (e : Equiv.Perm (Word p n)) : e ∈ sylow p n ↔ Tri e :=
  forall_congr' fun _ => lt_iff.symm

theorem Tri_agree {e : Word p n → Word p n} (h : Tri e) {i : Fin n} {x y : Word p n}
    (hxy : ∀ j < i, x j = y j) : e x i - x i = e y i - y i := lt_iff.1 (h i) x y hxy

theorem Tri_inv_agree {e : Word p n → Word p n} (h : Tri e) {i : Fin n} {x y : Word p n}
    (hxy : ∀ j < i, e x j = e y j) : ∀ j < i, x j = y j := by
  have : ∀ m : ℕ, ∀ j : Fin n, j.val < m → j < i → x j = y j := by
    intro m
    induction m with
    | zero => exact fun j hj => absurd hj (Nat.not_lt_zero _)
    | succ m ih =>
      intro j hj hji
      have h2 := Tri_agree h (i := j) (x := x) (y := y) fun k hk =>
        ih k (lt_of_lt_of_le hk (Nat.lt_succ_iff.1 hj)) (hk.trans hji)
      rw [hxy j hji] at h2
      exact sub_right_injective h2
  exact fun j hj => this _ j (Nat.lt_succ_self _) hj

theorem Tri_bij {e : Word p n → Word p n} (h : Tri e) : Function.Bijective e := by
  refine Finite.injective_iff_bijective.1 fun x y hxy => ?_
  ext j
  have h2 := Tri_agree h (i := j) (Tri_inv_agree h fun k _ => congrFun hxy k)
  rw [hxy] at h2
  exact sub_right_injective h2

theorem G_Tri {s : ℕ} {e : Equiv.Perm (Word p n)} (h : e ∈ G p n s) : Tri e := fun i => P_lt (h i)

/-- a map with triangular parts in the right spaces is an element of `G` -/
theorem exists_G {s : ℕ} (F : Fin n → Fn p n) (h : ∀ i, F i ∈ U (P s i)) :
    ∃ e ∈ G p n s, ∀ x i, e x i = x i + F i x := by
  have hp' : ∀ i, part (fun x i => x i + F i x) i = F i := by
    intro i; ext x
    exact add_sub_cancel_left _ _
  have ht : Tri (fun (x : Word p n) i => x i + F i x) := fun i => by rw [hp']; exact P_lt (h i)
  refine ⟨Equiv.ofBijective _ (Tri_bij ht), fun i => ?_, fun x i => rfl⟩
  change part (fun x i => x i + F i x) i ∈ _
  rw [hp']; exact h i

theorem one_P {s : ℕ} (i : Fin n) : (1 : Fn p n) ∈ U (P s i) := by
  rw [← mono_zE]
  exact mono_mem ⟨fun j hj => absurd (zE_val j) hj, Or.inl (by rw [deg_zE]; omega)⟩

theorem X_P {s : ℕ} {i j : Fin n} (h : j < i) : (X j : Fn p n) ∈ U (P s i) := by
  rw [X_eq]
  exact mono_mem ⟨un_lt' h, Or.inl (degN_un j).le⟩

theorem low {s : ℕ} {h : Equiv.Perm (Word p n)} (ht : Tri h)
    (hh : ∀ g ∈ G p n (s + 1), h⁻¹ * g * h ∈ G p n (s + 1)) (i : Fin n) (hi : i.val + 1 < n) :
    part h i ∈ U (P s i) := by
  obtain ⟨k, hk⟩ : ∃ k : Fin n, k.val = i.val + 1 := ⟨⟨i.val + 1, hi⟩, rfl⟩
  have hik : i < k := by change i.val < k.val; omega
  obtain ⟨g, hg, he⟩ := exists_G (s := s + 1) (p := p) (n := n) (fun l => if l = k then X i else 0) (by
    intro l
    split_ifs with hl
    · rw [hl]; exact X_P hik
    · exact Submodule.zero_mem _)
  have hu := hh g hg k
  have e : part (h⁻¹ * g * h : Equiv.Perm (Word p n)) k = X i + part h i := by
    ext x
    set u := (h⁻¹ * g * h : Equiv.Perm (Word p n)) x with hu
    have hux : h u = g (h x) := by
      rw [hu]; exact h.apply_symm_apply _
    have h1 : ∀ j < k, h u j = h x j := by
      intro j hj
      rw [hux, he, if_neg hj.ne]; exact add_zero _
    have h2 := Tri_agree ht (Tri_inv_agree ht h1)
    have h3 : h u k = h x k + h x i := by rw [hux, he, if_pos rfl]; rfl
    rw [h3] at h2
    change u k - x k = x i + (h x i - x i)
    linear_combination -h2
  rw [e] at hu
  have h4 : part h i ∈ U (P (s + 1) k) := by
    have := Submodule.sub_mem _ hu (X_P (s := s + 1) hik)
    rwa [add_sub_cancel_left] at this
  refine U_and (fun I h1 h2 => ⟨h1, h2.2.imp id fun h3 => by omega⟩) (ht i) h4

theorem top_diff {s : ℕ} {h : Equiv.Perm (Word p n)}
    (hh : ∀ g ∈ G p n (s + 1), h * g * h⁻¹ ∈ G p n (s + 1)) (l : Fin n)
    (hl : ∀ j < l, part h j ∈ U (P s j)) {g : Equiv.Perm (Word p n)} (hg : g ∈ G p n (s + 1))
    (hgl : ∀ x, g x l = x l) : (fun x => part h l (g x) - part h l x) ∈ U (P (s + 1) l) := by
  have := compU (s := s) le_rfl h hl (hh g hg l)
  convert this using 1
  ext x
  have e : (h * g * h⁻¹) (h x) = h (g x) := by
    change h (g (h⁻¹ (h x))) = _
    rw [show h⁻¹ (h x) = x from h.symm_apply_apply x]
  change (h (g x) l - g x l) - (h x l - x l) = (h * g * h⁻¹) (h x) l - h x l
  rw [e, hgl]; ring

theorem coef_diff (J : Ex p n) (g : Word p n → Word p n) (q : Fn p n) :
    coef J (fun x => q (g x) - q x) = ∑ K, coef K q * coef J (fun x => mono K (g x) - mono K x) := by
  have : ∀ q : Fn p n, coef J (fun x => q (g x) - q x)
      = (coef J ∘ₗ (LinearMap.funLeft (ZMod p) (ZMod p) g - LinearMap.id)) q := fun q => rfl
  rw [this]
  conv_lhs => rw [expand q]
  rw [map_sum]
  refine Finset.sum_congr rfl fun K _ => ?_
  rw [map_smul, this, smul_eq_mul]

/-- the exponents after `m` steps from the letter `b` to the monomial `d` -/
def sh (b : Fin n) (d : Fin n → ℕ) (e : Fin n → ℕ) (m : ℕ) : Fin n → ℕ :=
  fun i => (e i - if i = b then m else 0) + m * d i

theorem wtN_sh {b : Fin n} {d e : Fin n → ℕ} {m : ℕ} (hm : m ≤ e b) (hd : wtN d + 1 = b.val + 1) :
    wtN (sh b d e m) + m = wtN e := by
  unfold sh
  rw [wtN_add]
  have h1 : wtN (fun i => e i - if i = b then m else 0) + (b.val + 1) * m = wtN e := by
    have h3 : (b.val + 1) * m = wtN fun i => if i = b then m else 0 := by
      unfold wtN
      rw [Finset.sum_eq_single b]
      · simp only [if_true]
      · intro c _ hc; simp only [if_neg hc, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [h3, ← wtN_add]
    congr 1
    ext i
    split_ifs with h
    · subst h; omega
    · omega
  have h2 : wtN (fun i => m * d i) = m * wtN d := by
    unfold wtN; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [h2, ← h1, ← hd]; ring

theorem degN_sh {b : Fin n} {d e : Fin n → ℕ} {m : ℕ} (hm : m ≤ e b) (hd : degN d ≤ 1) :
    degN (sh b d e m) ≤ degN e := by
  unfold sh
  rw [degN_add]
  have h1 : degN (fun i => e i - if i = b then m else 0) + m = degN e := by
    have h3 : m = degN fun i => if i = b then m else 0 := by
      simp [degN]
    conv_lhs => rw [h3]
    rw [← degN_add]
    congr 1
    ext i
    split_ifs with h
    · subst h; omega
    · omega
  have h2 : degN (fun i => m * d i) = m * degN d := by
    unfold degN; rw [Finset.mul_sum]
  rw [h2]
  have : m * degN d ≤ m * 1 := Nat.mul_le_mul_left _ hd
  omega

theorem mono_move {b : Fin n} (K : Ex p n) (g : Word p n → Word p n) (d : Fin n → ℕ) (hdb : d b = 0)
    (hb : ∀ x, g x b = x b + mN d x) (ho : ∀ x i, i ≠ b → g x i = x i) :
    (fun x => mono K (g x) - mono K x)
      = ∑ m ∈ Icc 1 (K b).val, ((K b).val.choose m : ZMod p) • mN (sh b d (fun i => (K i).val) m) := by
  have key : (fun x => mono K (g x))
      = ∑ m ∈ range ((K b).val + 1), ((K b).val.choose m : ZMod p) • (mN (sh b d (fun i => (K i).val) m) : Fn p n) := by
    ext x
    have h1 : mono K (g x) = (x b + mN d x) ^ (K b).val * ∏ i ∈ univ.erase b, x i ^ (K i).val := by
      rw [← hb]
      refine (Finset.mul_prod_erase univ (fun i => g x i ^ (K i).val) (Finset.mem_univ b)).symm.trans ?_
      congr 1
      exact Finset.prod_congr rfl fun i hi => by rw [ho x i (Finset.ne_of_mem_erase hi)]
    rw [h1, add_comm (x b), add_pow, Finset.sum_mul, Finset.sum_apply]
    refine Finset.sum_congr rfl fun m hm => ?_
    have h2 : mN (sh b d (fun i => (K i).val) m) x
        = x b ^ ((K b).val - m) * (mN d x) ^ m * ∏ i ∈ univ.erase b, x i ^ (K i).val := by
      have h3 : (mN d x) ^ m = ∏ i, x i ^ (m * d i) := by
        unfold mN; rw [← Finset.prod_pow]
        exact Finset.prod_congr rfl fun i _ => by rw [← pow_mul, mul_comm]
      have h4 : x b ^ ((K b).val - m) * ∏ i ∈ univ.erase b, x i ^ (K i).val
          = ∏ i, x i ^ ((K i).val - if i = b then m else 0) := by
        rw [← Finset.mul_prod_erase univ _ (Finset.mem_univ b), if_pos rfl]
        congr 1
        exact Finset.prod_congr rfl fun i hi => by rw [if_neg (Finset.ne_of_mem_erase hi), Nat.sub_zero]
      rw [mul_right_comm, h3, h4, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => pow_add _ _ _
    rw [Pi.smul_apply, h2, smul_eq_mul]; ring
  have h0 : ((K b).val.choose 0 : ZMod p) • (mN (sh b d (fun i => (K i).val) 0) : Fn p n) = mono K := by
    rw [Nat.choose_zero_right, Nat.cast_one, one_smul]
    ext x
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [sh]
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos _), h0] at key
  ext x
  rw [congrFun key x, Pi.add_apply, add_sub_cancel_left]
  congr 1

theorem coef_mN (J : Ex p n) (e : Fin n → ℕ) :
    coef J (mN e) = if J = (fun i => red (e i)) then 1 else 0 := by rw [mN_red, coef_mono]

/-- the coefficient of `x^J`, one step below `x^I`, in the difference for `x^K` -/
theorem coef_step {b : Fin n} (I J K : Ex p n) (g : Word p n → Word p n) (d : Fin n → ℕ) (hdb : d b = 0)
    (hdw : wtN d + 1 = b.val + 1) (hdd : degN d ≤ 1) (hIb : (I b).val ≠ 0)
    (hJ : (fun i => (J i).val) = sh b d (fun i => (I i).val) 1)
    (hb : ∀ x, g x b = x b + mN d x) (ho : ∀ x i, i ≠ b → g x i = x i) :
    (K = I → coef J (fun x => mono K (g x) - mono K x) = ((I b).val : ZMod p)) ∧
    (K ≠ I → wt K ≤ wt I → coef J (fun x => mono K (g x) - mono K x) = 0) ∧
    (deg K ≤ 1 → 2 ≤ deg J → coef J (fun x => mono K (g x) - mono K x) = 0) := by
  have hwJ : wt J + 1 = wt I := by
    unfold wt; rw [hJ]; exact wtN_sh (by omega) hdw
  have hs : coef J (fun x => mono K (g x) - mono K x) = ∑ m ∈ Icc 1 (K b).val,
      ((K b).val.choose m : ZMod p) * if J = (fun i => red (sh b d (fun i => (K i).val) m i)) then 1 else 0 := by
    rw [mono_move K g d hdb hb ho, map_sum]
    exact Finset.sum_congr rfl fun m _ => by rw [map_smul, coef_mN, smul_eq_mul]
  have hle : ∀ m, J = (fun i => red (sh b d (fun i => (K i).val) m i)) →
      ∀ i, (J i).val ≤ sh b d (fun i => (K i).val) m i := fun m h i => by
    rw [h]; exact red_le _
  have hone : ∀ m ∈ Icc 1 (K b).val, wt K ≤ wt I →
      J = (fun i => red (sh b d (fun i => (K i).val) m i)) → m = 1 ∧ K = I := by
    intro m hm hw h
    rw [Finset.mem_Icc] at hm
    have h1 := wtN_sh (e := fun i => (K i).val) hm.2 hdw
    have h2 : wt J ≤ wtN (sh b d (fun i => (K i).val) m) := wtN_mono (hle m h)
    have hw' : wtN (fun i => (K i).val) ≤ wt I := hw
    have hm1 : m = 1 := by omega
    subst hm1
    refine ⟨rfl, ?_⟩
    have h3 := wtN_eq (hle 1 h) (by change _ ≤ wt J; omega)
    rw [hJ] at h3
    ext i
    have h4 : ((I i).val - if i = b then 1 else 0) + 1 * d i
        = ((K i).val - if i = b then 1 else 0) + 1 * d i := congrFun h3 i
    by_cases hi : i = b
    · subst hi
      rw [if_pos rfl] at h4
      omega
    · rw [if_neg hi] at h4
      omega
  refine ⟨fun hK => ?_, fun hK hw => ?_, fun hK hJ2 => ?_⟩
  · subst hK
    rw [hs, Finset.sum_eq_single 1]
    · rw [if_pos, Nat.choose_one_right, mul_one]
      ext i
      rw [← hJ]
      exact (red_of_lt (J i).isLt).symm
    · intro m hm h1
      rw [if_neg, mul_zero]
      exact fun h => h1 (hone m hm le_rfl h).1
    · intro h
      exact absurd (Finset.mem_Icc.2 ⟨le_rfl, by omega⟩) h
  · rw [hs]
    refine Finset.sum_eq_zero fun m hm => ?_
    rw [if_neg, mul_zero]
    exact fun h => hK (hone m hm hw h).2
  · rw [hs]
    refine Finset.sum_eq_zero fun m hm => ?_
    rw [if_neg, mul_zero]
    intro h
    have h1 : deg J ≤ degN (sh b d (fun i => (K i).val) m) := degN_mono (hle m h)
    have h2 := degN_sh (e := fun i => (K i).val) (Finset.mem_Icc.1 hm).2 hdd
    have h3 : degN (fun i => (K i).val) ≤ 1 := hK
    omega

omit hp in
theorem deg_le_wt (I : Ex p n) : deg I ≤ wt I :=
  Finset.sum_le_sum (s := univ) (f := fun i : Fin n => (I i).val) (g := fun i => (i.val + 1) * (I i).val)
    fun i _ => Nat.le_mul_of_pos_left _ (Nat.succ_pos _)

theorem degN_sub {b : Fin n} {e : Fin n → ℕ} (h : e b ≠ 0) :
    degN (fun i => e i - if i = b then 1 else 0) + 1 = degN e := by
  have h1 : degN e = degN (fun i => e i - if i = b then 1 else 0) + degN (un b) := by
    rw [← degN_add]
    congr 1
    ext i
    unfold un
    split_ifs with hi
    · subst hi; omega
    · omega
  rw [h1, degN_un]

omit hp in
theorem wt_bound (I : Ex p n) : wt I ≤ wtN fun _ : Fin n => p := wtN_mono fun i => (I i).isLt.le

theorem mN_P {s : ℕ} {b : Fin n} (d : Fin n → ℕ) (hd : d = (fun _ => 0) ∨ ∃ a < b, d = un a) :
    (mN d : Fn p n) ∈ U (P s b) := by
  rcases hd with rfl | ⟨a, ha, rfl⟩
  · have : (mN fun _ => 0 : Fn p n) = 1 := by ext x; simp [mN]
    rw [this]; exact one_P b
  · rw [mN_un]; exact X_P ha

/-- the choice of the step that lowers the weight by one and stays above degree one -/
theorem pick (h2p : p ≠ 2) (I : Ex p n) (hc : 2 ≤ deg I) (hw : 3 ≤ wt I) {C : Prop}
    (step : ∀ (b : Fin n) (d : Fin n → ℕ), (d = (fun _ => 0) ∨ ∃ a < b, d = un a) → (I b).val ≠ 0 →
      wtN d + 1 = b.val + 1 → (∀ i, sh b d (fun i => (I i).val) 1 i < p) →
      2 ≤ degN (sh b d (fun i => (I i).val) 1) → C) : C := by
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp [deg, degN] at hc
    · exact h
  have h2 := two_le_p (p := p)
  by_cases hstep : ∃ b a : Fin n, (I b).val ≠ 0 ∧ a.val + 1 = b.val ∧ (I a).val + 1 < p
  · obtain ⟨b, a, hIb, hab, ha⟩ := hstep
    have halt : a < b := by change a.val < b.val; omega
    have hsh : ∀ i, sh b (un a) (fun i => (I i).val) 1 i
        = ((I i).val - if i = b then 1 else 0) + un a i := fun i => by unfold sh; rw [one_mul]
    refine step b (un a) (Or.inr ⟨a, halt, rfl⟩) hIb (by rw [wtN_un]; omega) (fun i => ?_) ?_
    · rw [hsh]
      by_cases hi : i = a
      · subst hi; rw [un, if_pos rfl]; omega
      · rw [un, if_neg hi]; have := (I i).isLt; omega
    · have h3 : _ = deg I := degN_sub (e := fun i => (I i).val) hIb
      rw [show sh b (un a) (fun i => (I i).val) 1 = _ from funext hsh, degN_add, degN_un, h3]
      exact hc
  · push Not at hstep
    obtain ⟨z, hz⟩ : ∃ z : Fin n, z.val = 0 := ⟨⟨0, by omega⟩, rfl⟩
    have hsh : ∀ i, sh z (fun _ => 0) (fun i => (I i).val) 1 i = (I i).val - if i = z then 1 else 0 :=
      fun i => by unfold sh; rw [mul_zero, add_zero]
    have hdown : ∀ m : ℕ, ∀ b : Fin n, b.val = m + 1 → (I b).val ≠ 0 → p ≤ (I z).val + 1 := by
      intro m
      induction m with
      | zero => intro b hb h; exact hstep b z h (by omega)
      | succ m ihm =>
        intro b hb h
        have hb' := b.isLt
        have := hstep b ⟨m + 1, by omega⟩ h (by simp only; omega)
        exact ihm ⟨m + 1, by omega⟩ rfl (by omega)
    have hdeg : deg I = (I z).val + ∑ i ∈ univ.erase z, (I i).val :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ z)).symm
    have hz3 : 3 ≤ deg I ∧ (I z).val ≠ 0 := by
      by_cases hb : ∃ b : Fin n, b ≠ z ∧ (I b).val ≠ 0
      · obtain ⟨b, hbz, hb⟩ := hb
        have h3 : b.val ≠ 0 := fun k => hbz (Fin.ext (k.trans hz.symm))
        have h4 := hdown (b.val - 1) b (by omega) hb
        have h5 : (I b).val ≤ ∑ i ∈ univ.erase z, (I i).val :=
          Finset.single_le_sum (f := fun i => (I i).val) (fun i _ => Nat.zero_le _)
            (Finset.mem_erase.2 ⟨hbz, Finset.mem_univ _⟩)
        omega
      · push Not at hb
        have h3 : wt I = (I z).val := by
          unfold wt wtN
          rw [Finset.sum_eq_single z]
          · rw [hz]; ring
          · intro b _ hbz; simp only [hb b hbz, mul_zero]
          · intro h; exact absurd (Finset.mem_univ _) h
        have h4 : ∑ i ∈ univ.erase z, (I i).val = 0 :=
          Finset.sum_eq_zero fun i hi => hb i (Finset.ne_of_mem_erase hi)
        omega
    refine step z (fun _ => 0) (Or.inl rfl) hz3.2 (by simp [wtN, hz]) (fun i => ?_) ?_
    · rw [hsh]; have := (I i).isLt; omega
    · have h3 : _ = deg I := degN_sub (e := fun i => (I i).val) hz3.2
      rw [show sh z (fun _ => 0) (fun i => (I i).val) 1 = _ from funext hsh]
      omega

theorem top {s : ℕ} (h2p : p ≠ 2) (hs : s + 2 ≤ n) (l : Fin n) (hl : l.val + 1 = n) (q : Fn p n) (hq : q ∈ U (lt l))
    (hd : ∀ g ∈ G p n (s + 1), (∀ x, g x l = x l) → (fun x => q (g x) - q x) ∈ U (P (s + 1) l)) :
    q ∈ U (P s l) := by
  have h2 := two_le_p (p := p)
  suffices ∀ m : ℕ, ∀ I : Ex p n, (wtN fun _ : Fin n => p) - wt I = m → ¬ P s l I → coef I q = 0 from
    fun I hI => this _ I rfl hI
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro I hm hI
  by_cases hlt : lt l I
  swap
  · exact hq I hlt
  have hc : 2 ≤ deg I := by by_contra k; exact hI ⟨hlt, Or.inl (by omega)⟩
  have hw : l.val + 1 < wt I + s := by by_contra k; exact hI ⟨hlt, Or.inr (by omega)⟩
  -- one step from the letter `b` to `d`
  have step : ∀ (b : Fin n) (d : Fin n → ℕ), (d = (fun _ => 0) ∨ ∃ a < b, d = un a) → (I b).val ≠ 0 →
      wtN d + 1 = b.val + 1 → (∀ i, sh b d (fun i => (I i).val) 1 i < p) →
      2 ≤ degN (sh b d (fun i => (I i).val) 1) → coef I q = 0 := by
    intro b d hdc hIb hdw hr hdJ
    have hdb : d b = 0 := by
      rcases hdc with rfl | ⟨a, ha, rfl⟩
      · rfl
      · exact if_neg ha.ne'
    have hdd : degN d ≤ 1 := by
      rcases hdc with rfl | ⟨a, ha, rfl⟩
      · simp [degN]
      · exact (degN_un a).le
    have hbl : l ≠ b := (hlt b hIb).ne'
    obtain ⟨g, hg, he⟩ := exists_G (s := s + 1) (p := p) (n := n) (fun i => if i = b then mN d else 0) (by
      intro i
      split_ifs with hi
      · rw [hi]; exact mN_P d hdc
      · exact Submodule.zero_mem _)
    have h0 := hd g hg (fun x => by rw [he, if_neg hbl]; exact add_zero _)
    let J : Ex p n := fun i => ⟨sh b d (fun i => (I i).val) 1 i, hr i⟩
    have hJ : (fun i => (J i).val) = sh b d (fun i => (I i).val) 1 := rfl
    have hwJ : wt J + 1 = wt I := wtN_sh (by omega) hdw
    have hdJ' : 2 ≤ deg J := hdJ
    have h1 := h0 J (by
      rintro ⟨-, h3 | h3⟩ <;> omega)
    have cs := fun K => coef_step I J K g d hdb hdw hdd hIb hJ
      (fun x => by rw [he, if_pos rfl]) (fun x i hi => by rw [he, if_neg hi]; exact add_zero _)
    rw [coef_diff, Finset.sum_eq_single I] at h1
    · rw [(cs I).1 rfl] at h1
      refine (mul_eq_zero.1 h1).resolve_right fun k => ?_
      rw [ZMod.natCast_eq_zero_iff] at k
      exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hIb) k) (not_le.2 (I b).isLt)
    · intro K _ hK
      by_cases hwK : wt K ≤ wt I
      · rw [(cs K).2.1 hK hwK, mul_zero]
      · by_cases hdK : deg K ≤ 1
        · rw [(cs K).2.2 hdK hdJ', mul_zero]
        · have := wt_bound K
          rw [ih _ (by omega) K rfl, zero_mul]
          rintro ⟨-, h3 | h3⟩ <;> omega
    · intro k; exact absurd (Finset.mem_univ _) k
  exact pick h2p I hc (by omega) step

theorem norm_eq {s : ℕ} (h2p : p ≠ 2) (hs : s + 2 ≤ n) :
    Subgroup.normalizer (G p n (s + 1) : Set (Equiv.Perm (Word p n))) ⊓ sylow p n = G p n s := by
  refine le_antisymm (fun h hh => ?_) (le_inf (le_norm s) fun h hh => (Tri_sylow h).2 (G_Tri hh))
  have ht := (Tri_sylow h).1 (Subgroup.mem_inf.1 hh).2
  replace hh := (Subgroup.mem_inf.1 hh).1
  have h1 : ∀ g ∈ G p n (s + 1), h * g * h⁻¹ ∈ G p n (s + 1) := fun g hg =>
    (Subgroup.mem_normalizer_iff.1 hh g).1 hg
  have h2 : ∀ g ∈ G p n (s + 1), h⁻¹ * g * h ∈ G p n (s + 1) := fun g hg => by
    have := (Subgroup.mem_normalizer_iff.1 (Subgroup.inv_mem _ hh) g).1 hg
    rwa [inv_inv] at this
  intro i
  by_cases hi : i.val + 1 < n
  · exact low ht h2 i hi
  · have hin : i.val + 1 = n := by have := i.isLt; omega
    refine top h2p hs i hin _ (ht i) fun g hg hgl => top_diff h1 i (fun j hj => low ht h2 j ?_) hg hgl
    have : j.val < i.val := hj
    omega

theorem aff_const {f : Fn p n} (h : f ∈ U (fun I : Ex p n => deg I ≤ 1)) (a x y : Word p n) :
    f (x + a) - f x = f (y + a) - f y := by
  have key : ∀ I : Ex p n, deg I ≤ 1 → (mono I : Fn p n) (x + a) - mono I x = mono I (y + a) - mono I y := by
    intro I hI
    rcases card1 hI with rfl | ⟨j, rfl⟩
    · rw [mono_zE]; rfl
    · rw [mono_un]
      change (x j + a j) - x j = (y j + a j) - y j
      ring
  have h2 : ∀ w : Word p n, f w = ∑ I, coef I f * mono I w := fun w => by
    conv_lhs => rw [expand f, Finset.sum_apply]
    rfl
  rw [h2, h2, h2, h2, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun I _ => ?_
  by_cases hI : deg I ≤ 1
  · rw [← mul_sub, ← mul_sub, key I hI]
  · rw [h I hI]; ring

theorem conj_trans {s : ℕ} (hs : s + 1 = n) {e : Equiv.Perm (Word p n)} (he : e ∈ G p n s)
    {t : Equiv.Perm (Word p n)} (ht : t ∈ translations p n) : e * t * e⁻¹ ∈ translations p n := by
  obtain ⟨a, ha⟩ := ht
  have h1 : ∀ i, part e i ∈ U (fun I : Ex p n => deg I ≤ 1) := fun i =>
    U_mono (fun I hI => by
      rcases hI.2 with h | h
      · exact h
      · have := deg_le_wt I
        have := i.isLt
        omega) (he i)
  refine ⟨fun i => (part e i (0 + a) - part e i 0) + a i, fun y => ?_⟩
  ext i
  obtain ⟨x, rfl⟩ : ∃ x, e x = y := e.surjective y
  change e (t (e⁻¹ (e x))) i = e x i + ((part e i (0 + a) - part e i 0) + a i)
  rw [show e⁻¹ (e x) = x from e.symm_apply_apply x, ha, ← aff_const (h1 i) a x 0]
  change _ = e x i + ((e (x + a) i - (x i + a i)) - (e x i - x i) + a i)
  ring

theorem of_norm {e : Equiv.Perm (Word p n)}
    (h : ∀ t ∈ translations p n, e * t * e⁻¹ ∈ translations p n) (i : Fin n) :
    part e i ∈ U (fun I : Ex p n => deg I ≤ 1) := by
  have key : ∀ a x, part e i (x + a) - part e i x = part e i a - part e i 0 := by
    intro a
    obtain ⟨b, hb⟩ := h ⟨fun x => x + a, fun x => x - a, fun x => add_sub_cancel_right x a,
      fun x => sub_add_cancel x a⟩ ⟨a, fun _ => rfl⟩
    have h2 : ∀ x, part e i (x + a) - part e i x = b i - a i := by
      intro x
      have h1 : e (e⁻¹ (e x) + a) i = e x i + b i := congrFun (hb (e x)) i
      rw [show e⁻¹ (e x) = x from e.symm_apply_apply x] at h1
      change (e (x + a) i - (x i + a i)) - (e x i - x i) = _
      rw [h1]; ring
    intro x
    rw [h2 x, ← h2 0, zero_add]
  let q : Word p n →+ ZMod p :=
    { toFun := fun x => part e i x - part e i 0
      map_zero' := sub_self _
      map_add' := fun x y => by
        have := key y x
        linear_combination this }
  let q' : Word p n →ₗ[ZMod p] ZMod p := AddMonoidHom.toZModLinearMap p q
  have h3 : part e i = (∑ j, q' (Pi.single j 1) • X j) + part e i 0 • (1 : Fn p n) := by
    ext x
    have h4 := LinearMap.pi_apply_eq_sum_univ q' x
    have h5 : q' x = part e i x - part e i 0 := rfl
    rw [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one,
      ← sub_eq_iff_eq_add, ← h5, h4]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h6 : (Pi.single j 1 : Word p n) = fun k => if j = k then 1 else 0 := by
      ext k; rw [Pi.single_apply]; exact if_congr eq_comm rfl rfl
    rw [h6]
    exact mul_comm _ _
  rw [h3]
  refine Submodule.add_mem _ (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ ?_)
  · rw [X_eq]; exact mono_mem (degN_un j).le
  · rw [← mono_zE]; exact mono_mem (by rw [deg_zE]; omega)

theorem chain_zero {s : ℕ} (hs : s + 1 = n) : chain p n 0 = G p n s := by
  ext e
  change e ∈ Subgroup.normalizer (translations p n : Set (Equiv.Perm (Word p n))) ⊓ sylow p n ↔ _
  rw [Subgroup.mem_inf, Subgroup.mem_normalizer_iff, Tri_sylow]
  constructor
  · rintro ⟨h1, h2⟩ i
    exact U_and (fun I a b => ⟨a, Or.inl b⟩) (h2 i) (of_norm (fun t ht => (h1 t).1 ht) i)
  · intro h
    refine ⟨fun t => ⟨fun ht => conj_trans hs h ht, fun ht => ?_⟩, G_Tri h⟩
    have := conj_trans hs ((G p n s).inv_mem h) ht
    rwa [inv_inv, show e⁻¹ * (e * t * e⁻¹) * e = t by group] at this

theorem chain_eq (h2p : p ≠ 2) (k : ℕ) : ∀ s, s + 1 + k = n → chain p n k = G p n s := by
  induction k with
  | zero => intro s hs; exact chain_zero hs
  | succ k ih =>
    intro s hs
    change Subgroup.normalizer (chain p n k : Set (Equiv.Perm (Word p n))) ⊓ sylow p n = _
    rw [ih (s + 1) (by omega)]
    exact norm_eq h2p (by omega)

open Classical in
theorem card_U (Q : Ex p n → Prop) : Nat.card (U Q) = p ^ (univ.filter Q).card := by
  have hb : Function.Bijective (fun (f : U Q) (I : {I // Q I}) => coef I.1 f.1) := by
    constructor
    · intro f g h
      refine Subtype.ext ?_
      rw [expand f.1, expand g.1]
      refine Finset.sum_congr rfl fun I _ => ?_
      by_cases hI : Q I
      · rw [show coef I f.1 = coef I g.1 from congrFun h ⟨I, hI⟩]
      · rw [f.2 I hI, g.2 I hI]
    · intro c
      have hm : ∀ J, coef J (∑ I, (if h : Q I then c ⟨I, h⟩ else 0) • mono I)
          = if h : Q J then c ⟨J, h⟩ else 0 := by
        intro J
        rw [map_sum, Finset.sum_eq_single J]
        · rw [map_smul, coef_mono, if_pos rfl, smul_eq_mul, mul_one]
        · intro I _ hI
          rw [map_smul, coef_mono, if_neg hI.symm, smul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      refine ⟨⟨_, fun J hJ => (hm J).trans (dif_neg hJ)⟩, ?_⟩
      ext I
      change coef I.1 _ = _
      rw [hm, dif_pos I.2]
  rw [Nat.card_eq_of_bijective _ hb, Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card,
    Fintype.card_subtype]

open Classical in
theorem card_G (s : ℕ) : Nat.card (G p n s) = p ^ ∑ i : Fin n, (univ.filter (P (p := p) s i)).card := by
  have hb : Function.Bijective (fun (e : G p n s) (i : Fin n) => (⟨part e.1 i, e.2 i⟩ : U (P s i))) := by
    constructor
    · intro e f h
      refine Subtype.ext (Equiv.ext fun x => ?_)
      ext i
      have := congrFun (Subtype.ext_iff.1 (congrFun h i)) x
      exact sub_left_injective this
    · intro F
      obtain ⟨e, he, h⟩ := exists_G (s := s) (fun i => (F i).1) fun i => (F i).2
      refine ⟨⟨e, he⟩, ?_⟩
      ext i x
      change e x i - x i = (F i).1 x
      rw [h, add_sub_cancel_left]
  rw [Nat.card_eq_of_bijective _ hb, Nat.card_pi, Finset.prod_congr rfl fun i _ => card_U (P s i),
    Finset.prod_pow_eq_pow_sum]

/-- the parts `j + 1`, each `I j` times -/
def pt (I : Ex p n) : Multiset ℕ := ∑ j, Multiset.replicate (I j).val (j.val + 1)

omit hp in
theorem mem_pt {I : Ex p n} {a : ℕ} (h : a ∈ pt I) : ∃ j : Fin n, a = j.val + 1 := by
  unfold pt at h
  rw [Multiset.mem_sum] at h
  obtain ⟨j, -, hj⟩ := h
  exact ⟨j, Multiset.eq_of_mem_replicate hj⟩

omit hp in
theorem count_pt (I : Ex p n) (j : Fin n) : (pt I).count (j.val + 1) = (I j).val := by
  unfold pt
  rw [Multiset.count_sum', Finset.sum_eq_single j]
  · exact Multiset.count_replicate_self _ _
  · intro k _ hk
    rw [Multiset.count_replicate, if_neg]
    intro h; exact hk (Fin.ext (Nat.succ.inj h))
  · intro h; exact absurd (Finset.mem_univ _) h

omit hp in
theorem sum_pt (I : Ex p n) : (pt I).sum = wt I := by
  unfold pt
  rw [Multiset.sum_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [Multiset.sum_replicate, smul_eq_mul, mul_comm]

omit hp in
theorem card_pt (I : Ex p n) : (pt I).card = deg I := by
  unfold pt
  rw [Multiset.card_sum]
  exact Finset.sum_congr rfl fun j _ => Multiset.card_replicate _ _

/-- the partition of the exponents `I` -/
def toPart (m : ℕ) (I : Ex p n) (h : wt I = m) : Nat.Partition m where
  parts := pt I
  parts_pos := by
    intro a ha
    obtain ⟨j, rfl⟩ := mem_pt ha
    exact Nat.succ_pos _
  parts_sum := (sum_pt I).trans h

open Classical in
theorem card_t (i : Fin n) (m : ℕ) (hm : m ≤ i.val + 1) :
    (univ.filter fun I : Ex p n => lt i I ∧ 2 ≤ deg I ∧ wt I = m).card = t p m := by
  have h2 := two_le_p (p := p)
  unfold t
  refine Finset.card_bij (fun I hI => toPart m I (Finset.mem_filter.1 hI).2.2.2) ?_ ?_ ?_
  · intro I hI
    rw [Finset.mem_filter] at hI
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_, fun a ha => ?_⟩
    · change 2 ≤ (pt I).card
      rw [card_pt]; exact hI.2.2.1
    · obtain ⟨j, rfl⟩ := mem_pt ha
      change (pt I).count _ ≤ _
      rw [count_pt]
      have := (I j).isLt
      omega
  · intro I _ J _ h
    have h1 : pt I = pt J := congrArg Nat.Partition.parts h
    ext j
    rw [← count_pt I j, h1, count_pt]
  · intro q hq
    rw [Finset.mem_filter] at hq
    have hle : ∀ a ∈ q.parts, a < m := by
      intro a ha
      have hs := q.parts_sum
      obtain ⟨r, hr⟩ := Multiset.exists_cons_of_mem ha
      rw [hr, Multiset.sum_cons] at hs
      have hc := hq.2.1
      rw [hr, Multiset.card_cons] at hc
      obtain ⟨c, hc'⟩ : ∃ c, c ∈ r := Multiset.card_pos_iff_exists_mem.1 (by omega)
      have := Multiset.le_sum_of_mem hc'
      have := q.parts_pos (i := c) (by rw [hr]; exact Multiset.mem_cons_of_mem hc')
      omega
    have hcnt : ∀ a, q.parts.count a < p := by
      intro a
      by_cases ha : a ∈ q.parts
      · have := hq.2.2 a ha; omega
      · rw [Multiset.count_eq_zero_of_notMem ha]; omega
    let I : Ex p n := fun j => ⟨q.parts.count (j.val + 1), hcnt _⟩
    have hpt : pt I = q.parts := by
      ext a
      by_cases ha : ∃ j : Fin n, a = j.val + 1
      · obtain ⟨j, rfl⟩ := ha
        rw [count_pt]
      · rw [Multiset.count_eq_zero_of_notMem fun h => ha (mem_pt h), Multiset.count_eq_zero_of_notMem]
        intro h
        have h3 := hle a h
        have h4 := q.parts_pos h
        have h5 := i.isLt
        exact ha ⟨⟨a - 1, by omega⟩, (Nat.sub_add_cancel h4).symm⟩
    have hwt : wt I = m := by rw [← sum_pt, hpt, q.parts_sum]
    refine ⟨I, ?_, Nat.Partition.ext hpt⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun j hj => ?_, ?_, hwt⟩
    · have := hle (j.val + 1) (Multiset.count_ne_zero.1 hj)
      change j.val < i.val
      omega
    · rw [← card_pt, hpt]; exact hq.2.1

omit hp in
theorem t_zero : t p 0 = 0 := by
  unfold t
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro q _ ⟨h, -⟩
  obtain ⟨c, hc⟩ := Multiset.card_pos_iff_exists_mem.1 (by omega : 0 < q.parts.card)
  have h1 := Multiset.le_sum_of_mem hc
  have h2 := q.parts_pos hc
  rw [q.parts_sum] at h1
  omega

open Classical in
theorem card_step (s : ℕ) (i : Fin n) :
    (univ.filter (P (p := p) s i)).card = (univ.filter (P (p := p) (s + 1) i)).card + t p (i.val + 1 - s) := by
  have h : (univ.filter fun I : Ex p n => lt i I ∧ 2 ≤ deg I ∧ wt I + s = i.val + 1).card
      = t p (i.val + 1 - s) := by
    rcases le_or_gt s (i.val + 1) with hs | hs
    · rw [← card_t i (i.val + 1 - s) (Nat.sub_le _ _)]
      refine congrArg _ (Finset.filter_congr fun I _ => ?_)
      rw [show (wt I + s = i.val + 1) ↔ (wt I = i.val + 1 - s) by omega]
    · rw [Nat.sub_eq_zero_of_le hs.le, t_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro I _ ⟨-, -, h⟩
      omega
  rw [← h, ← Finset.card_union_of_disjoint]
  · refine congrArg _ (Finset.ext fun I => ?_)
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, P]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hc : deg I ≤ 1
      · exact Or.inl ⟨h1, Or.inl hc⟩
      · by_cases hw : wt I + (s + 1) ≤ i.val + 1
        · exact Or.inl ⟨h1, Or.inr hw⟩
        · exact Or.inr ⟨h1, by omega, by omega⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2, h3⟩)
      · exact ⟨h1, h2.imp id fun h => by omega⟩
      · exact ⟨h1, Or.inr h3.le⟩
  · rw [Finset.disjoint_filter]
    rintro I _ ⟨-, h1⟩ ⟨-, h2, h3⟩
    omega

omit hp in
theorem sum_t (s m : ℕ) : ∑ i ∈ range (s + m), t p (i + 1 - s) = ∑ j ∈ Icc 1 m, t p j := by
  induction m with
  | zero =>
    rw [add_zero]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [Nat.sub_eq_zero_of_le hi, t_zero]
  | succ m ih =>
    rw [← add_assoc, Finset.sum_range_succ, ih, Finset.sum_Icc_succ_top (by omega)]
    congr 2
    omega


/-- the normalizer half -/
theorem finalN (h2p : p ≠ 2) (k : ℕ) (hk : 1 ≤ k) (hn : k ≤ n - 1) :
    chain p n (k - 1) ≤ chain p n k ∧
    (chain p n (k - 1)).relIndex (chain p n k) = p ^ ∑ j ∈ Icc 1 (k + 1), t p j := by
  classical
  obtain ⟨s, rfl⟩ : ∃ s, n = s + (k + 1) := ⟨n - (k + 1), by omega⟩
  rw [chain_eq h2p k s (by omega), chain_eq h2p (k - 1) (s + 1) (by omega)]
  refine ⟨G_le s, ?_⟩
  have h1 := Subgroup.relIndex_mul_relIndex ⊥ (G p (s + (k + 1)) (s + 1)) (G p (s + (k + 1)) s) bot_le (G_le s)
  rw [Subgroup.relIndex_bot_left, Subgroup.relIndex_bot_left, card_G, card_G s,
    Finset.sum_congr rfl fun i _ => card_step s i, Finset.sum_add_distrib, pow_add] at h1
  have h2 := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hp.out.pos) h1
  rw [h2, Fin.sum_univ_eq_sum_range (fun i => t p (i + 1 - s)), sum_t]

def QL (s : ℕ) (b : LieBasis p n) : Prop := deg b.1.1 ≤ 1 ∨ wt b.1.1 + s ≤ b.1.2.val + 1

/-- the terms of the idealizer chain -/
def ML (p n s : ℕ) [Fact p.Prime] : Submodule (ZMod p) (LieMod p n) where
  carrier := {f | ∀ b, ¬ QL s b → f b = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun {f g} hf hg b h => by rw [Pi.add_apply, hf b h, hg b h, add_zero]
  smul_mem' := fun c f hf b h => by rw [Pi.smul_apply, hf b h, smul_zero]

theorem deriv_ne {j : Fin n} {A B C : Ex p n} (h : derivCoeff j A B C ≠ 0) :
    (A j).val ≠ 0 ∧ wt C + (j.val + 1) = wt A + wt B ∧ deg C + 1 = deg A + deg B := by
  unfold derivCoeff at h
  split_ifs at h with hC
  · have hA : (A j).val ≠ 0 := fun k => h (by rw [k, Nat.cast_zero])
    have h1 : ∀ i, (C i).val + un j i = (A i).val + (B i).val := by
      intro i
      rw [hC i]
      unfold un
      split_ifs with hi
      · subst hi; omega
      · omega
    refine ⟨hA, ?_, ?_⟩
    · rw [← wtN_un j]
      exact (wtN_add _ _).symm.trans ((congrArg wtN (funext h1)).trans (wtN_add _ _))
    · rw [← degN_un j]
      exact (degN_add _ _).symm.trans ((congrArg degN (funext h1)).trans (degN_add _ _))
  · exact absurd rfl h

theorem deriv_deg1 {j : Fin n} {A B C : Ex p n} (h : derivCoeff j A B C ≠ 0) (hA : deg A ≤ 1) :
    C = B ∧ wt A = j.val + 1 := by
  have h1 := (deriv_ne h).1
  have hun : ∀ i, (A i).val = un j i := by
    rcases card1 hA with rfl | ⟨a, rfl⟩
    · exact absurd (zE_val j) h1
    · have : j = a := by
        by_contra k
        exact h1 (if_neg k)
      subst this
      exact fun i => rfl
  constructor
  · unfold derivCoeff at h
    split_ifs at h with hC
    · ext i
      rw [hC i, hun i]
      unfold un
      split_ifs <;> omega
    · exact absurd rfl h
  · have : (fun i => (A i).val) = un j := funext hun
    unfold wt
    rw [this, wtN_un]

theorem wt_le_basis {s : ℕ} {b : LieBasis p n} (h : QL (s + 1) b) : wt b.1.1 + 1 ≤ b.1.2.val + 1 := by
  rcases h with h | h
  · exact wt_card1 b.2 h
  · omega

theorem struct_ne {a b c : LieBasis p n} (h : structCoeff a b c ≠ 0) :
    (c.1.2 = a.1.2 ∧ derivCoeff b.1.2 a.1.1 b.1.1 c.1.1 ≠ 0) ∨
      (c.1.2 = b.1.2 ∧ derivCoeff a.1.2 b.1.1 a.1.1 c.1.1 ≠ 0) := by
  unfold structCoeff at h
  by_cases h1 : c.1.2 = a.1.2 ∧ derivCoeff b.1.2 a.1.1 b.1.1 c.1.1 ≠ 0
  · exact Or.inl h1
  · by_cases h2 : c.1.2 = b.1.2 ∧ derivCoeff a.1.2 b.1.1 a.1.1 c.1.1 ≠ 0
    · exact Or.inr h2
    · refine absurd ?_ h
      have e1 : (if c.1.2 = a.1.2 then derivCoeff b.1.2 a.1.1 b.1.1 c.1.1 else 0) = 0 := by
        split_ifs with k
        · by_contra k'; exact h1 ⟨k, k'⟩
        · rfl
      have e2 : (if c.1.2 = b.1.2 then derivCoeff a.1.2 b.1.1 a.1.1 c.1.1 else 0) = 0 := by
        split_ifs with k
        · by_contra k'; exact h2 ⟨k, k'⟩
        · rfl
      rw [e1, e2, sub_zero]

theorem struct_QL {s : ℕ} {a b c : LieBasis p n} (ha : QL s a) (hb : QL (s + 1) b)
    (h : structCoeff a b c ≠ 0) : QL (s + 1) c := by
  rcases struct_ne h with ⟨hc, hd⟩ | ⟨hc, hd⟩
  · obtain ⟨h1, h2, h3⟩ := deriv_ne hd
    have h4 : b.1.2.val < a.1.2.val := a.2 _ h1
    have h5 := wt_le_basis hb
    unfold QL
    rw [hc]
    rcases ha with ha | ha
    · obtain ⟨h6, h7⟩ := deriv_deg1 hd ha
      rw [h6]
      rcases hb with hb | hb
      · exact Or.inl hb
      · exact Or.inr (by omega)
    · exact Or.inr (by omega)
  · obtain ⟨h1, h2, h3⟩ := deriv_ne hd
    have h4 : a.1.2.val < b.1.2.val := b.2 _ h1
    unfold QL
    rw [hc]
    rcases hb with hb | hb
    · obtain ⟨h6, h7⟩ := deriv_deg1 hd hb
      rw [h6]
      rcases ha with ha | ha
      · exact Or.inl ha
      · exact Or.inr (by omega)
    · have h5 : wt a.1.1 ≤ a.1.2.val + 1 := by
        rcases ha with ha | ha
        · have := wt_card1 a.2 ha; omega
        · omega
      exact Or.inr (by omega)

theorem ML_le_ideal (s : ℕ) : ML p n s ≤ idealizer (ML p n (s + 1)) := by
  intro z hz h hh c hc
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
  by_cases ha : QL s a
  · by_cases hb : QL (s + 1) b
    · by_cases hs : structCoeff a b c = 0
      · rw [hs, mul_zero]
      · exact absurd (struct_QL ha hb hs) hc
    · rw [hh b hb, mul_zero, zero_mul]
  · rw [hz a ha, zero_mul, zero_mul]

theorem bracket_single (z : LieMod p n) (b c : LieBasis p n) :
    bracket z (Pi.single b 1) c = ∑ a, z a * structCoeff a b c := by
  unfold bracket
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single b]
  · rw [Pi.single_eq_same, mul_one]
  · intro d _ hd; rw [Pi.single_eq_of_ne hd, mul_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem single_ML {s : ℕ} {b : LieBasis p n} (h : QL s b) : (Pi.single b 1 : LieMod p n) ∈ ML p n s := by
  intro c hc
  refine Pi.single_eq_of_ne ?_ _
  rintro rfl
  exact hc h

/-- exponents that are all below `p` -/
def toE (e : Fin n → ℕ) (h : ∀ i, e i < p) : Ex p n := fun i => ⟨e i, h i⟩

/-- the bracket with `x^d d_b` reads off one coefficient -/
theorem read_step (z : LieMod p n) (a : LieBasis p n) (b : Fin n) (d : Fin n → ℕ) (hdp : ∀ i, d i < p)
    (hdl : ∀ j, d j ≠ 0 → j < b) (hab : (a.1.1 b).val ≠ 0) (J : LieBasis p n) (hJ2 : J.1.2 = a.1.2)
    (hJ : (fun i => (J.1.1 i).val) = sh b d (fun i => (a.1.1 i).val) 1) :
    bracket z (Pi.single ⟨(toE d hdp, b), hdl⟩ 1) J = z a * ((a.1.1 b).val : ZMod p) := by
  have hba : b < a.1.2 := a.2 b hab
  have hsh : ∀ i, (J.1.1 i).val = ((a.1.1 i).val - if i = b then 1 else 0) + d i := fun i => by
    have := congrFun hJ i
    simp only [sh, one_mul] at this
    exact this
  rw [bracket_single, Finset.sum_eq_single a]
  · congr 1
    unfold structCoeff
    rw [if_pos hJ2, if_neg (by rw [hJ2]; exact hba.ne'), sub_zero]
    unfold derivCoeff
    exact if_pos hsh
  · intro e _ he
    by_cases hs : structCoeff e ⟨(toE d hdp, b), hdl⟩ J = 0
    · rw [hs, mul_zero]
    · exfalso
      rcases struct_ne hs with ⟨h1, h2⟩ | ⟨h1, -⟩
      · have h3 : (e.1.1 b).val ≠ 0 := (deriv_ne h2).1
        apply he
        refine Subtype.ext (Prod.ext ?_ (h1.symm.trans hJ2))
        unfold derivCoeff at h2
        split_ifs at h2 with hC
        · ext i
          have h4 := hC i
          rw [hsh i] at h4
          change _ = _ + d i at h4
          by_cases hi : i = b
          · subst hi
            rw [if_pos rfl] at h4
            omega
          · rw [if_neg hi] at h4
            omega
        · exact absurd rfl h2
      · have h3 : J.1.2 = b := h1
        rw [hJ2] at h3
        exact hba.ne' h3
  · intro h; exact absurd (Finset.mem_univ _) h

theorem natCast_ne {m : ℕ} (h0 : m ≠ 0) (h : m < p) : (m : ZMod p) ≠ 0 := by
  intro k
  rw [ZMod.natCast_eq_zero_iff] at k
  exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero h0) k) (not_le.2 h)

omit hp in
theorem sh_lt {a : LieBasis p n} {b : Fin n} {d : Fin n → ℕ} (hdl : ∀ j, d j ≠ 0 → j < b)
    (hab : (a.1.1 b).val ≠ 0) (j : Fin n) (hj : sh b d (fun i => (a.1.1 i).val) 1 j ≠ 0) : j < a.1.2 := by
  by_cases h : (a.1.1 j).val = 0
  · refine (hdl j fun k => hj ?_).trans (a.2 b hab)
    simp [sh, h, k]
  · exact a.2 j h

theorem ideal_ML {s : ℕ} (h2p : p ≠ 2) (hs : s + 2 ≤ n) : idealizer (ML p n (s + 1)) = ML p n s := by
  refine le_antisymm (fun z hz a ha => ?_) (ML_le_ideal s)
  have h2 := two_le_p (p := p)
  have hc : 2 ≤ deg a.1.1 := by by_contra k; exact ha (Or.inl (by omega))
  have hw : a.1.2.val + 1 < wt a.1.1 + s := by by_contra k; exact ha (Or.inr (by omega))
  by_cases hl : a.1.2.val + 1 < n
  · -- the bracket with `x_l d_(l + 1)`
    obtain ⟨k, hk⟩ : ∃ k : Fin n, k.val = a.1.2.val + 1 := ⟨⟨_, hl⟩, rfl⟩
    have hlk : a.1.2 < k := by change a.1.2.val < k.val; omega
    let b : LieBasis p n := ⟨(unE a.1.2, k), un_lt' hlk⟩
    let c : LieBasis p n := ⟨(a.1.1, k), fun j hj => (a.2 j hj).trans hlk⟩
    have h1 := hz _ (single_ML (b := b) (s := s + 1) (Or.inl (degN_un _).le)) c (by
      rintro (h3 | h3)
      · have h4 : deg a.1.1 ≤ 1 := h3
        omega
      · have h4 : wt a.1.1 + (s + 1) ≤ k.val + 1 := h3
        omega)
    rw [bracket_single, Finset.sum_eq_single a] at h1
    · have h3 : structCoeff a b c = -1 := by
        unfold structCoeff
        rw [if_neg (show ¬ k = a.1.2 from hlk.ne'), if_pos rfl, zero_sub]
        congr 1
        unfold derivCoeff
        rw [if_pos]
        · have : ((unE a.1.2 : Ex p n) a.1.2).val = 1 := if_pos rfl
          change (((unE a.1.2 : Ex p n) a.1.2).val : ZMod p) = 1
          rw [this, Nat.cast_one]
        · intro i
          change (a.1.1 i).val = (un a.1.2 i - if i = a.1.2 then 1 else 0) + (a.1.1 i).val
          unfold un
          split_ifs <;> omega
      rw [h3] at h1
      simpa using h1
    · intro e _ he
      by_cases hs' : structCoeff e b c = 0
      · rw [hs', mul_zero]
      · exfalso
        rcases struct_ne hs' with ⟨h3, h4⟩ | ⟨-, h4⟩
        · have h5 : k = e.1.2 := h3
          have h6 := e.2 k (deriv_ne h4).1
          rw [← h5] at h6
          exact lt_irrefl _ h6
        · have h6 : e.1.2 = a.1.2 := by
            by_contra k'
            exact (deriv_ne h4).1 (if_neg k')
          have h7 := (deriv_deg1 h4 (degN_un _).le).1
          exact he (Subtype.ext (Prod.ext h7.symm h6))
    · intro h; exact absurd (Finset.mem_univ _) h
  · have hin := a.1.2.isLt
    refine pick h2p a.1.1 hc (by omega) fun b d hdc hIb hdw hr hdJ => ?_
    have hdl : ∀ j, d j ≠ 0 → j < b := by
      rcases hdc with rfl | ⟨c, hcb, rfl⟩
      · exact fun j hj => absurd rfl hj
      · intro j hj
        have : j = c := by by_contra k; exact hj (if_neg k)
        rw [this]; exact hcb
    have hdp : ∀ i, d i < p := by
      rcases hdc with rfl | ⟨c, hcb, rfl⟩
      · exact fun i => by change 0 < p; omega
      · exact fun i => un_lt c i
    have hdd : degN d ≤ 1 := by
      rcases hdc with rfl | ⟨c, hcb, rfl⟩
      · simp [degN]
      · exact (degN_un c).le
    let J : LieBasis p n := ⟨(toE _ hr, a.1.2), sh_lt hdl hIb⟩
    have hwJ : wt J.1.1 + 1 = wt a.1.1 := wtN_sh (by omega) hdw
    have hdJ' : 2 ≤ deg J.1.1 := hdJ
    have h1 := hz _ (single_ML (b := ⟨(toE d hdp, b), hdl⟩) (s := s + 1) (Or.inl hdd)) J (by
      rintro (h3 | h3)
      · omega
      · have h4 : wt J.1.1 + (s + 1) ≤ a.1.2.val + 1 := h3
        omega)
    rw [read_step z a b d hdp hdl hIb J rfl rfl] at h1
    exact (mul_eq_zero.1 h1).resolve_right (natCast_ne hIb (a.1.1 b).isLt)

theorem ideal_zero {s : ℕ} (hs : s + 1 = n) : idealizer (lieT p n) = ML p n s := by
  have hT : ∀ b : LieBasis p n, (∃ j, (b.1.1 j).val ≠ 0) ↔ deg b.1.1 ≠ 0 := by
    intro b
    unfold deg degN
    rw [Ne, Finset.sum_eq_zero_iff]
    push Not
    exact ⟨fun ⟨j, hj⟩ => ⟨j, Finset.mem_univ _, hj⟩, fun ⟨j, _, hj⟩ => ⟨j, hj⟩⟩
  have h2 := two_le_p (p := p)
  refine le_antisymm (fun z hz a ha => ?_) (fun z hz h hh c hc => ?_)
  · have hc : 2 ≤ deg a.1.1 := by by_contra k; exact ha (Or.inl (by omega))
    obtain ⟨b, hb⟩ := (hT a).2 (by omega)
    have hr : ∀ i, sh b (fun _ => 0) (fun i => (a.1.1 i).val) 1 i < p := fun i => by
      have := (a.1.1 i).isLt
      unfold sh
      rw [mul_zero, add_zero]
      exact (Nat.sub_le _ _).trans_lt this
    let J : LieBasis p n := ⟨(toE _ hr, a.1.2), sh_lt (fun j hj => absurd rfl hj) hb⟩
    have hdJ : deg J.1.1 + 1 = deg a.1.1 := by
      refine Eq.trans ?_ (degN_sub (e := fun i => (a.1.1 i).val) hb)
      refine congrArg (degN · + 1) (funext fun i => ?_)
      change sh b (fun _ => 0) (fun i => (a.1.1 i).val) 1 i = _
      unfold sh
      rw [mul_zero, add_zero]
    have hp0 : ∀ i : Fin n, (fun _ => 0 : Fin n → ℕ) i < p := fun i => by change 0 < p; omega
    have hl0 : ∀ j : Fin n, (fun _ => 0 : Fin n → ℕ) j ≠ 0 → j < b := fun j hj => absurd rfl hj
    have h1 := hz (Pi.single ⟨(toE (fun _ => 0) hp0, b), hl0⟩ 1) (by
      intro c hc
      refine Pi.single_eq_of_ne ?_ _
      rintro rfl
      obtain ⟨j, hj⟩ := hc
      exact hj rfl) J ((hT J).2 (by omega))
    rw [read_step z a b _ hp0 hl0 hb J rfl rfl] at h1
    exact (mul_eq_zero.1 h1).resolve_right (natCast_ne hb (a.1.1 b).isLt)
  · refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    by_cases ha : QL s a
    · by_cases hb : deg b.1.1 = 0
      · by_cases hs' : structCoeff a b c = 0
        · rw [hs', mul_zero]
        · exfalso
          have ha1 : deg a.1.1 ≤ 1 := by
            rcases ha with ha | ha
            · exact ha
            · have := deg_le_wt a.1.1
              have := a.1.2.isLt
              omega
          have hc' := (hT c).1 hc
          rcases struct_ne hs' with ⟨-, h4⟩ | ⟨-, h4⟩
          · have := (deriv_ne h4).2.2; omega
          · exact (hT b).1 ⟨_, (deriv_ne h4).1⟩ hb
      · rw [hh b ((hT b).2 hb), mul_zero, zero_mul]
    · rw [hz a ha, zero_mul, zero_mul]

theorem lieChain_eq (h2p : p ≠ 2) (k : ℕ) : ∀ s, s + 1 + k = n → lieChain p n k = ML p n s := by
  induction k with
  | zero => intro s hs; exact ideal_zero hs
  | succ k ih =>
    intro s hs
    change idealizer (lieChain p n k) = _
    rw [ih (s + 1) (by omega)]
    exact ideal_ML h2p (by omega)

theorem ML_le (s : ℕ) : ML p n (s + 1) ≤ ML p n s := fun _ h b hb =>
  h b fun k => hb (k.imp id fun h => by omega)

open Classical in
theorem card_ML (s : ℕ) : Nat.card (ML p n s) = p ^ ∑ i : Fin n, (univ.filter (P (p := p) s i)).card := by
  have hb : Function.Bijective (fun (f : ML p n s) (b : {b : LieBasis p n // QL s b}) => f.1 b.1) := by
    constructor
    · intro f g h
      refine Subtype.ext (funext fun b => ?_)
      by_cases hb : QL s b
      · exact congrFun h ⟨b, hb⟩
      · rw [f.2 b hb, g.2 b hb]
    · intro c
      refine ⟨⟨fun b => if h : QL s b then c ⟨b, h⟩ else 0, fun b hb => dif_neg hb⟩, ?_⟩
      ext b
      exact dif_pos b.2
  let e : {b : LieBasis p n // QL s b} ≃ Σ i : Fin n, {I : Ex p n // P s i I} :=
    { toFun := fun b => ⟨b.1.1.2, ⟨b.1.1.1, b.1.2, b.2⟩⟩
      invFun := fun x => ⟨⟨(x.2.1, x.1), x.2.2.1⟩, x.2.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_eq_of_bijective _ hb, Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card,
    Fintype.card_congr e, Fintype.card_sigma]
  congr 1
  exact Finset.sum_congr rfl fun i _ => Fintype.card_subtype _

theorem finalL (h2p : p ≠ 2) (k : ℕ) (hk : 1 ≤ k) (hn : k ≤ n - 1) :
    lieChain p n (k - 1) ≤ lieChain p n k ∧
    (lieChain p n (k - 1)).toAddSubgroup.relIndex (lieChain p n k).toAddSubgroup
      = p ^ ∑ j ∈ Icc 1 (k + 1), t p j := by
  classical
  obtain ⟨s, rfl⟩ : ∃ s, n = s + (k + 1) := ⟨n - (k + 1), by omega⟩
  rw [lieChain_eq h2p k s (by omega), lieChain_eq h2p (k - 1) (s + 1) (by omega)]
  refine ⟨ML_le s, ?_⟩
  have h1 := AddSubgroup.relIndex_mul_relIndex ⊥ (ML p (s + (k + 1)) (s + 1)).toAddSubgroup
    (ML p (s + (k + 1)) s).toAddSubgroup bot_le (ML_le s)
  have e1 : ∀ r, Nat.card (ML p (s + (k + 1)) r).toAddSubgroup
      = p ^ ∑ i : Fin (s + (k + 1)), (univ.filter (P (p := p) r i)).card := card_ML
  rw [AddSubgroup.relIndex_bot_left, AddSubgroup.relIndex_bot_left, e1, e1 s,
    Finset.sum_congr rfl fun i _ => card_step s i, Finset.sum_add_distrib, pow_add] at h1
  have h2 := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hp.out.pos) h1
  rw [h2, Fin.sum_univ_eq_sum_range (fun i => t p (i + 1 - s)), sum_t]

omit hp in
theorem final : ∀ p n i : ℕ, p.Prime → p ≠ 2 → 1 ≤ i → i ≤ n - 1 →
    (chain p n (i - 1) ≤ chain p n i ∧
      (chain p n (i - 1)).relIndex (chain p n i) = p ^ ∑ j ∈ Icc 1 (i + 1), t p j) ∧
    (lieChain p n (i - 1) ≤ lieChain p n i ∧
      (lieChain p n (i - 1)).toAddSubgroup.relIndex (lieChain p n i).toAddSubgroup =
        p ^ ∑ j ∈ Icc 1 (i + 1), t p j) := by
  intro p n i hp h2p h1 hi
  have : Fact p.Prime := ⟨hp⟩
  exact ⟨finalN h2p i h1 hi, finalL h2p i h1 hi⟩

end OMA.P_arxiv_2301_06347_c2

open OMA.S_arxiv_2301_06347_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2301_06347_c2.main := by
  exact OMA.P_arxiv_2301_06347_c2.final
