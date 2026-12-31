import OMAReductions.R_mo_169232_R2
import Mathlib

-- Credit: @Aranduil
-- Source: https://mathoverflow.net/questions/169232

/-!
For any partition of the integers into m arithmetic progressions, all
moduli are at most 2^(m-1). Erasing a progression of larger modulus
would leave a cover of 2^(m-1) consecutive integers but not of all ℤ.

Source: Crittenden and Vanden Eynden (1969), Any n arithmetic
progressions covering the first 2^n integers cover all the integers.
For the exponential sum method see Balister, Bollobás, Morris,
Sahasrabudhe and Tiba, Covering intervals with arithmetic progressions,
https://par.nsf.gov/servlets/purl/10165575 .

The sources of ev and the original distinct-moduli cw are linked below.
We extend cw to repeated moduli, apply it to a disjoint partition,
and deduce finiteness of sign-preserving permutations at fixed stride.
-/

namespace ProgressionCover

open Finset

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/72764806f283f491752f69a57ab088858493e7f5/proofs/Erdos1189.erdos_1189.variants.simpson.lean#L8-L35 (via LTS Wiki)
theorem ev {ι : Type*} (s : Finset ι) (ω : ι → ℂ) (hω : ∀ i, ω i ≠ 0) (x : ℤ) : ∀ b : ι → ℂ,
    (∀ z, x ≤ z → z < x + s.card → ∑ i ∈ s, b i * ω i ^ z = 0) →
    ∀ z : ℤ, ∑ i ∈ s, b i * ω i ^ z = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    intro b h
    simp only [card_insert_of_notMem hj] at h
    have e (z : ℤ) : ∑ i ∈ insert j s, b i * ω i ^ (z + 1) = ω j * (∑ i ∈ insert j s, b i * ω i ^ z) +
        ∑ i ∈ s, b i * (ω i - ω j) * ω i ^ z := by
      simp only [sum_insert hj, zpow_add_one₀ (hω _), mul_add, mul_sum, add_assoc, ← sum_add_distrib]
      congr 1
      · ring
      · exact sum_congr rfl fun i _ => by ring
    have k := ih _ fun z h1 h2 => by
      have := e z
      rw [h _ (by omega) (by push_cast; omega), h _ h1 (by push_cast; omega)] at this
      simpa using this.symm
    simp only [k, add_zero] at e
    intro z
    induction z using Int.inductionOn' (b := x) with
    | zero => exact h _ le_rfl (by push_cast; omega)
    | succ z _ ih => rw [e, ih, mul_zero]
    | pred z _ ih =>
      have := e (z - 1)
      rw [sub_add_cancel, ih] at this
      simpa [hω] using this.symm

-- Adapted for labelled classes, allowing repeated moduli.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/72764806f283f491752f69a57ab088858493e7f5/proofs/Erdos1189.erdos_1189.variants.simpson.lean#L39-L58 (via LTS Wiki)
theorem cover {ι : Type} (N : Finset ι) (d : ι → ℕ) (p : ∀ m ∈ N, 0 < d m) (a : ι → ℤ) (x : ℤ)
    (w : ∀ z : ℤ, x ≤ z → z < x + 2 ^ N.card → ∃ m ∈ N, z ≡ a m [ZMOD d m]) :
    ∀ z : ℤ, ∃ m ∈ N, z ≡ a m [ZMOD d m] := by
  classical
  let ζ : ι → ℂ := fun m => Complex.exp (2 * Real.pi * Complex.I / d m)
  have q : ∀ m, ζ m ≠ 0 := fun m => Complex.exp_ne_zero _
  have u : ∀ z : ℤ, (∃ m ∈ N, z ≡ a m [ZMOD d m]) ↔ ∏ m ∈ N, (1 - ζ m ^ (z - a m)) = 0 := by
    intro z
    rw [prod_eq_zero_iff]
    refine exists_congr fun m => and_congr_right fun hm => ?_
    rw [sub_eq_zero, eq_comm, (Complex.isPrimitiveRoot_exp (d m) (p m hm).ne').zpow_eq_one_iff_dvd, Int.modEq_iff_dvd, dvd_sub_comm]
  have v : ∀ z : ℤ, ∏ m ∈ N, (1 - ζ m ^ (z - a m))
      = ∑ t ∈ N.powerset, (∏ m ∈ t, (-(ζ m ^ (-a m)))) * (∏ m ∈ t, ζ m) ^ z := by
    intro z
    rw [prod_congr rfl fun m _ => show 1 - ζ m ^ (z - a m) = -(ζ m ^ (-a m)) * ζ m ^ z + 1 by
      rw [sub_eq_add_neg z, zpow_add₀ (q m)]; ring, prod_add]
    refine sum_congr rfl fun t _ => ?_
    rw [prod_const_one, mul_one, prod_mul_distrib, prod_zpow]
  simp only [u, v] at w ⊢
  exact ev _ _ (fun t => prod_ne_zero_iff.2 fun m _ => q m) x _ (by simpa using w)

theorem bounded {ι : Type} (I : Finset ι) (f : ℤ → ι) (c : ι → ℤ)
    (into : ∀ u, f u ∈ I) (onto : ∀ i ∈ I, ∃ u, f u = i)
    (pos : ∀ i ∈ I, 0 < c i)
    (same : ∀ u v, f u = f v ↔ c (f u) ∣ v-u) :
    ∀ i ∈ I, c i ≤ (2:ℤ)^(I.card - 1) := by
  classical
  intro i hi
  by_contra! hbig
  obtain ⟨y,hy⟩ := onto i hi
  choose! a ha using onto
  let d := fun j => (c j).natAbs
  have hd (j : ι) (hj : j ∈ I.erase i) : 0 < d j := by
    exact Int.natAbs_pos.mpr (pos _ (mem_erase.mp hj).2).ne'
  have match_class (j : ι) (hj : j ∈ I) (v : ℤ) :
      v ≡ a j [ZMOD d j] ↔ f v = j := by
    rw [Int.modEq_iff_dvd, dvd_sub_comm]
    unfold d
    rw [Int.natAbs_dvd]
    have h := same (a j) v
    rw [ha j hj] at h
    exact h.symm.trans eq_comm
  have window (z : ℤ) (lo : y+1 ≤ z) (high : z < y+1+2^(I.erase i).card) :
      ∃ j ∈ I.erase i, z ≡ a j [ZMOD d j] := by
    have ne : f z ≠ i := by
      intro hz
      have hv := (same y z).mp (hy.trans hz.symm)
      rw [hy] at hv
      have h := Int.le_of_dvd (show 0 < z-y by omega) hv
      rw [card_erase_of_mem hi] at high
      omega
    exact ⟨f z,mem_erase.mpr ⟨ne,into z⟩,(match_class _ (into z) z).mpr rfl⟩
  obtain ⟨j,hj,hv⟩ := cover (I.erase i) d hd a (y+1) window y
  exact (mem_erase.mp hj).1 (((match_class _ (mem_erase.mp hj).2 y).mp hv).symm.trans hy)

/-- For a fixed positive stride in the domain, no affine-on-classes
permutation can have an arbitrarily large stride on one of its images. -/
theorem stride_bound (L : ℤ) (hL : 0 < L) :
    ∀ (g : Equiv.Perm ℤ) (c : ℤ → ℤ),
      (∀ x, 0 < c x) → (∀ x k : ℤ, g (x+k*L) = g x + k*c x) →
      ∀ r : ℤ, 0 ≤ r → r < L → c r ≤ (2:ℤ)^(L.toNat - 1) := by
  let I := Finset.Ico (0 : ℤ) L
  intro g c hpos walk
  let f : ℤ → ℤ := fun y => g.symm y % L
  have into (y : ℤ) : f y ∈ I := Finset.mem_Ico.mpr
    ⟨Int.emod_nonneg _ hL.ne', Int.emod_lt_of_pos _ hL⟩
  have onto (r : ℤ) (hr : r ∈ I) : ∃ y, f y = r := by
    obtain ⟨h0,h1⟩ := Finset.mem_Ico.mp hr
    exact ⟨g r, by simp only [f, Equiv.symm_apply_apply, Int.emod_eq_of_lt h0 h1]⟩
  have pos (i : ℤ) (_ : i ∈ I) := hpos i
  have rep (y : ℤ) : g (f y) + g.symm y / L * c (f y) = y := by
    rw [← walk]
    unfold f
    rw [Int.emod_add_ediv_mul, Equiv.apply_symm_apply]
  have same (u v : ℤ) : f u = f v ↔ c (f u) ∣ v-u := by
    constructor
    · intro he
      have hv := rep v
      rw [← he] at hv
      refine ⟨g.symm v / L - g.symm u / L, ?_⟩
      linear_combination rep u - hv
    · rintro ⟨k,hk⟩
      have h : g (f u + (g.symm u / L + k)*L) = v := by
        rw [walk]
        linear_combination rep u - hk
      have h' := congrArg g.symm h
      rw [Equiv.symm_apply_apply] at h'
      change f u = g.symm v % L
      obtain ⟨h0,h1⟩ := Finset.mem_Ico.mp (into u)
      rw [← h', Int.add_mul_emod_self_right, Int.emod_eq_of_lt h0 h1]
  intro r h0 h1
  simpa only [I, Int.card_Ico, sub_zero] using
    bounded I f c into onto pos same r (Finset.mem_Ico.mpr ⟨h0,h1⟩)

/-- The only additional condition needed for finiteness is preservation
of the nonnegative half-line. This pins down the image of each residue
to the canonical representative of its image class. -/
theorem finite_sign_preserving (L : ℤ) (hL : 0 < L) :
    {g : Equiv.Perm ℤ | (∀ x : ℤ, 0 ≤ g x ↔ 0 ≤ x) ∧
      ∀ x : ℤ, ∃ c : ℤ, 0 < c ∧ ∀ k : ℤ, g (x+k*L) = g x+k*c}.Finite := by
  let B : ℤ := 2^(L.toNat - 1)
  have hB := stride_bound L hL
  let I := Finset.Ico (0 : ℤ) L
  let code := fun (g : Equiv.Perm ℤ) (x : ↥I) => (g x, g (x.val+L) - g x)
  let box := Set.Icc (0 : ℤ) B ×ˢ Set.Icc (0 : ℤ) B
  have hf : box.Finite := (Set.finite_Icc _ _).prod (Set.finite_Icc _ _)
  apply Set.Finite.of_injOn (f := code) (t := {a : ↥I → ℤ × ℤ | ∀ x, a x ∈ box})
    _ _ (Set.Finite.pi' (fun _ => hf))
  · rintro g ⟨hsgn,hg⟩ r
    choose c pos walk using hg
    obtain ⟨h0,h1⟩ := Finset.mem_Ico.mp r.property
    have cap : c r.val ≤ B := hB g c pos walk r.val h0 h1
    have hneg : g (r.val + -1*L) < 0 := lt_of_not_ge (fun h => by
      have := (hsgn _).mp h
      omega)
    rw [walk] at hneg
    have hg0 := (hsgn r.val).mpr h0
    have hr := walk r.val 1
    rw [one_mul,one_mul] at hr
    change (g r.val, g (r.val+L) - g r.val) ∈ Set.Icc _ _ ×ˢ Set.Icc _ _
    rw [hr]
    exact ⟨⟨hg0, by omega⟩, ⟨by omega, by omega⟩⟩
  · rintro g ⟨_,hg⟩ h ⟨_,hh⟩ he
    ext x
    let r := x % L
    have hr : r ∈ I := Finset.mem_Ico.mpr ⟨Int.emod_nonneg _ hL.ne', Int.emod_lt_of_pos _ hL⟩
    have eq := congrFun he ⟨r,hr⟩
    change (g r,g (r+L) - g r) = (h r,h (r+L) - h r) at eq
    obtain ⟨a,_,ha⟩ := hg r
    obtain ⟨b,_,hb⟩ := hh r
    have ag := ha 1
    have bh := hb 1
    simp only [one_mul] at ag bh
    rw [ag,bh] at eq
    simp only [add_sub_cancel_left, Prod.mk.injEq] at eq
    calc
      g x = g (r + x/L * L) := by rw [show r+x/L*L=x from Int.emod_add_ediv_mul x L]
      _ = h (r + x/L * L) := by rw [ha,hb,eq.1,eq.2]
      _ = h x := by rw [show r+x/L*L=x from Int.emod_add_ediv_mul x L]


/-- The order on a progression with canonical least nonnegative
representative agrees in sign with the order on its integral indices. -/
lemma sign_progression {r m : ℤ} (hr : 0 ≤ r) (hm : r < m) (k : ℤ) :
    0 ≤ r + k*m ↔ 0 ≤ k := by
  constructor
  · intro hn
    by_contra! h
    have hu := mul_le_mul_of_nonneg_right (show k ≤ -1 by omega) (show 0 ≤ m by omega)
    omega
  · intro hk
    exact add_nonneg hr (mul_nonneg hk (hr.trans hm.le))

lemma sign_swap {x a b m n : ℤ} (ha : 0 ≤ a) (hm : a < m) (hb : 0 ≤ b) (hn : b < n)
    (hx : x % m = a) : 0 ≤ b + (x-a)/m*n ↔ 0 ≤ x := by
  have he : a + (x-a)/m*m = x := by
    have hd : m ∣ x-a := (Int.modEq_iff_dvd.mp (show a ≡ x [ZMOD m] by
      change a % m = x % m
      rw [hx, Int.emod_eq_of_lt ha hm]))
    rw [Int.ediv_mul_cancel hd]
    ring
  exact (sign_progression hb hn _).trans ((sign_progression ha hm _).symm.trans (by rw [he]))

/-- Closing a family of sign-preserving permutations under products and
inverses does not lose sign preservation. -/
lemma sign_closure {S : Set (Equiv.Perm ℤ)}
    (base : ∀ g ∈ S, ∀ x : ℤ, 0 ≤ g x ↔ 0 ≤ x)
    (g : Equiv.Perm ℤ) (hg : g ∈ Subgroup.closure S) : ∀ x : ℤ, 0 ≤ g x ↔ 0 ≤ x := by
  induction hg using Subgroup.closure_induction with
  | mem g h => exact base g h
  | one => exact fun _ => Iff.rfl
  | mul g h _ _ ig ih => exact fun x => (ig (h x)).trans (ih x)
  | inv g _ ig =>
    intro x
    change 0 ≤ g.symm x ↔ 0 ≤ x
    simpa only [Equiv.apply_symm_apply] using (ig (g.symm x)).symm

open OMA.S_mo_169232

/-- Sign preservation is standard for class transpositions. See
S. Kohl, A simple group generated by involutions interchanging residue
classes of the integers, and the GAP RCWA manual, §2.4. -/
theorem sign_CT (g : Equiv.Perm ℤ) (hg : g ∈ CT) :
    ∀ x : ℤ, 0 ≤ g x ↔ 0 ≤ x := by
  refine sign_closure ?_ g hg
  rintro h ⟨a,m,b,n,ha,hm,hb,hn,_,he⟩ x
  rw [he]
  unfold ctFun
  split
  · exact sign_swap ha hm hb hn ‹_›
  · split
    · exact sign_swap hb hn ha hm ‹_›
    · exact Iff.rfl

theorem finite_CT (L : ℤ) (hL : 0 < L) :
    {g : Equiv.Perm ℤ | g ∈ CT ∧ ∀ x : ℤ, ∃ c : ℤ, 0 < c ∧
      ∀ k : ℤ, g (x+k*L) = g x+k*c}.Finite :=
  (finite_sign_preserving L hL).subset (fun g hg => ⟨sign_CT g hg.1, hg.2⟩)

end ProgressionCover

theorem OMA.solution : OMA.R_mo_169232_R2.H2 :=
  ProgressionCover.finite_CT
