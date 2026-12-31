import OMAReductions.R_transitive_ca_mixing_R1
import Mathlib

-- Credit: @Qwert-ly

/- A finite information argument. The two halves of a long trace have
sublinear mutual information. A forbidden return would impose linearly
many independent exclusions on their product distribution. -/

noncomputable section
open Classical
open scoped BigOperators
open OMA.S_transitive_ca_mixing
open Filter

namespace TraceReturns

abbrev X (k : ℕ) := ℤ → Fin k
abbrev Box (k n : ℕ) := Fin (2*n+1) → Fin k

variable {k : ℕ}

def W (m : ℕ) (x y : X k) : Prop := ∀ i : ℤ, i.natAbs ≤ m → x i = y i

def Loc (m : ℕ) (f : X k → ℝ) : Prop := ∀ x y, W m x y → f x = f y

def sh (a : ℤ) (x : X k) : X k := fun i => x (a+i)

def idx (n : ℕ) (i : ℤ) : Fin (2*n+1) :=
  ⟨((i+n) % (2*(n : ℤ)+1)).toNat, by
    have := Int.emod_lt_of_pos (i+n) (show 0 < 2*(n : ℤ)+1 by omega)
    omega⟩

def row {n : ℕ} (x : Box k n) : X k := fun i => x (idx n i)
def cut (n : ℕ) (x : X k) : Box k n := fun j => x ((j.val : ℤ)-n)

lemma idx_val {n : ℕ} {i : ℤ} (hi : i.natAbs ≤ n) :
    ((idx n i).val : ℤ) = i+n := by
  dsimp [idx]
  rw [Int.emod_eq_of_lt (by omega) (by omega)]
  omega

lemma read_cut {n : ℕ} (x : X k) {i : ℤ} (hi : i.natAbs ≤ n) :
    row (cut n x) i = x i := by
  unfold row cut
  rw [idx_val hi, add_sub_cancel_right]

lemma cut_row {n : ℕ} (x : Box k n) : cut n (row x) = x := by
  funext j
  change x (idx n ((j.val : ℤ)-n)) = x j
  congr 1
  apply Fin.ext
  have hj := j.isLt
  have h := idx_val (n := n) (i := (j.val : ℤ)-n) (by omega)
  omega

lemma cut_iff {n : ℕ} {x y : X k} : cut n x = cut n y ↔ W n x y := by
  constructor
  · intro h i hi
    rw [← read_cut x hi, ← read_cut y hi, h]
  · intro h
    funext j
    exact h _ (by have := j.isLt; omega)

lemma flow (A : CA) (a b : ℕ) (x : X A.k) :
    A.iter (a+b) x = A.iter b (A.iter a x) := by
  induction b with
  | zero => rfl
  | succ b ih => exact congrArg A.step ih

lemma space (A : CA) (d : ℤ) (x : X A.k) :
    A.step (sh d x) = sh d (A.step x) := by
  funext i
  unfold CA.step sh
  congr 1
  funext j
  congr 1
  omega

lemma move (A : CA) (t : ℕ) (d : ℤ) (x : X A.k) :
    A.iter t (sh d x) = sh d (A.iter t x) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change A.step (A.iter t (sh d x)) = _
    rw [ih, space]; rfl

lemma cone (A : CA) (t m : ℕ) {x y : X A.k} (h : W (m+A.r*t) x y) :
    W m (A.iter t x) (A.iter t y) := by
  induction t generalizing m with
  | zero => simpa [CA.iter] using h
  | succ t ih =>
    rw [Nat.mul_succ, Nat.add_comm (A.r*t), ← Nat.add_assoc] at h
    have hh := ih (m+A.r) h
    intro i hi
    change A.f (fun j => A.iter t x (i - A.r + j)) =
      A.f (fun j => A.iter t y (i - A.r + j))
    congr 1
    funext j
    exact hh _ (by have := j.isLt; omega)

lemma wrap (A : CA) {n : ℕ} (x : Box A.k n) :
    row (cut n (A.step (row x))) = A.step (row x) := by
  funext i
  change A.step (row x) (((idx n i).val : ℤ)-n) = A.step (row x) i
  unfold CA.step
  congr 1
  funext j
  unfold row
  apply congrArg x
  apply Fin.ext
  have hp : 0 < 2*(n : ℤ)+1 := by omega
  have hv : ((idx n i).val : ℤ) = (i+n) % (2*(n : ℤ)+1) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hp.ne')
  change (((((idx n i).val : ℤ)-n - A.r + j.val) + n) % (2*(n : ℤ)+1)).toNat =
    ((i - A.r + j.val + n) % (2*(n : ℤ)+1)).toNat
  rw [show (((idx n i).val : ℤ)-n - A.r + j.val) + n =
        ((idx n i).val : ℤ) + ((j.val : ℤ)-A.r) by omega,
      show i - (A.r : ℤ) + j.val + n = (i+n) + ((j.val : ℤ)-A.r) by omega,
      hv, Int.emod_add_emod]

def av (n : ℕ) (f : X k → ℝ) : ℝ := 𝔼 x : Box k n, f (row x)

lemma av_congr (n : ℕ) {f g : X k → ℝ} (h : ∀ x, f x = g x) :
    av n f = av n g := congrArg (av n) (funext h)

variable [NeZero k]

lemma av_const (n : ℕ) (c : ℝ) : av n (fun _ : X k => c) = c :=
  Fintype.expect_const c

-- Random translation on one subinterval refreshes its letters independently.
lemma factor {m n d : ℕ} (fit : d+m ≤ n) (f g : X k → ℝ) (hf : Loc m f)
    (hg : ∀ x y : X k, (∀ i : ℤ, i.natAbs ≤ n → (i : ℤ) < (d : ℤ)-m → x i = y i) →
      g x = g y) :
    av n (fun x => f (sh d x) * g x) = av m f * av n g := by
  let mask (z : Box k m) : Box k n := cut n (fun i =>
    if i < (d : ℤ)-m then 0 else row z (i-d))
  let F (x : Box k n) := f (sh d (row x)) * g (row x)
  have h₁ (z : Box k m) : (𝔼 x, F x) = 𝔼 x, F (x + mask z) :=
    (Fintype.expect_equiv (Equiv.addRight (mask z)) (fun x => F (x + mask z)) F
      (fun _ => rfl)).symm
  have h₂ (x : Box k n) : (𝔼 z : Box k m, F (x + mask z)) =
      av m f * g (row x) := by
    unfold av
    rw [Finset.expect_mul]
    apply Fintype.expect_equiv (Equiv.addLeft (cut m (sh d (row x))))
    intro z
    apply congrArg₂ (· * ·)
    · apply hf
      intro i hi
      change row x (d+i) + row (mask z) (d+i) =
        row (cut m (sh d (row x))) i + row z i
      unfold mask
      rw [read_cut _ (show ((d : ℤ)+i).natAbs ≤ n by omega), read_cut _ hi,
        if_neg (by omega), show (d : ℤ)+i-d = i by omega]; rfl
    · apply hg
      intro i hi hlt
      change row x i + row (mask z) i = row x i
      unfold mask
      rw [read_cut _ hi, if_pos hlt, add_zero]
  calc
    av n (fun x => f (sh d x) * g x) = 𝔼 _z : Box k m, 𝔼 x, F x :=
      (Fintype.expect_const _).symm
    _ = 𝔼 z : Box k m, 𝔼 x, F (x + mask z) :=
      Finset.expect_congr rfl (fun z _ => h₁ z)
    _ = 𝔼 x, 𝔼 z : Box k m, F (x + mask z) := by
      exact Finset.expect_comm _ _ (fun z x => F (x + mask z))
    _ = av m f * av n g := by
      simp_rw [h₂]
      exact (Finset.mul_expect ..).symm

lemma stable {m n : ℕ} {f : X k → ℝ} (hf : Loc m f) (h : m ≤ n) :
    av n f = av m f := by
  have a := factor (d := 0) (n := n) (by omega : 0+m ≤ n) f (fun _ => 1)
    hf (by intros; rfl)
  have e : (fun x : X k => f (sh ((0 : ℕ) : ℤ) x) * 1) = f := by
    funext x
    show f (sh ((0 : ℕ) : ℤ) x) * 1 = f x
    rw [mul_one]
    congr 1
    funext i
    simp [sh]
  rw [e] at a
  simpa [av_const] using a

def many (d n : ℕ) (f : ℕ → X k → ℝ) (x : X k) :=
  ∏ j ∈ Finset.range n, f j (sh (d*j : ℕ) x)

lemma independent {m d n N : ℕ} (hd : 2*m < d) (hn : d*n ≤ N)
    (f : ℕ → X k → ℝ) (hf : ∀ j, Loc m (f j)) :
    av N (many d n f) = ∏ j ∈ Finset.range n, av m (f j) := by
  induction n with
  | zero =>
    have e : many d 0 f = fun _ : X k => 1 := by
      funext x
      simp [many]
    rw [e, av_const, Finset.prod_range_zero]
  | succ n ih =>
    rw [Nat.mul_succ] at hn
    have h := factor (d := d*n) (n := N) (by omega : d*n+m ≤ N)
      (f n) (many d n f) (hf n) (by
        intro x y he
        apply Finset.prod_congr rfl
        intro j hj
        apply hf j
        intro i hi
        have a : d*(j+1) ≤ d*n := Nat.mul_le_mul_left d (Finset.mem_range.mp hj)
        rw [Nat.mul_succ] at a
        exact he ((d*j : ℕ)+i) (by omega) (by omega))
    rw [ih (by omega)] at h
    rw [Finset.prod_range_succ, mul_comm]
    refine Eq.trans (av_congr N ?_) h
    intro x
    unfold many
    rw [Finset.prod_range_succ, mul_comm]


def Bounded (A : CA) (R : ℕ) : Prop :=
  ∀ x y : X A.k, A.step x = A.step y → W R x y → x = y

variable {A : CA} [NeZero A.k] {R : ℕ}

lemma domination (hb : Bounded A R) (N : ℕ) (f : X A.k → ℝ) (hf : ∀ x, 0 ≤ f x) :
    av N (fun x => f (A.step x)) ≤ (Fintype.card (Box A.k R) : ℝ) * av N f := by
  let e : Box A.k N → Box A.k R × Box A.k N :=
    fun x => (cut R (row x), cut N (A.step (row x)))
  have he : Function.Injective e := by
    intro x y h
    have h₁ : cut R (row x) = cut R (row y) := congrArg Prod.fst h
    have h₂ : cut N (A.step (row x)) = cut N (A.step (row y)) := congrArg Prod.snd h
    have heq := congrArg row h₂
    rw [wrap, wrap] at heq
    have hh := congrArg (cut N) (hb _ _ heq (cut_iff.mp h₁))
    simpa only [cut_row] using hh
  let g : Box A.k R × Box A.k N → ℝ := fun p => f (row p.2)
  apply le_of_mul_le_mul_left _ (show 0 < (Fintype.card (Box A.k N) : ℝ) by positivity)
  unfold av
  rw [mul_left_comm _ (Fintype.card (Box A.k R) : ℝ),
    Fintype.card_mul_expect, Fintype.card_mul_expect]
  calc
    _ = ∑ p ∈ Finset.univ.image e, g p := by
      rw [Finset.sum_image he.injOn]
      simp only [g, e, wrap]
    _ ≤ ∑ p, g p := Finset.sum_le_univ_sum_of_nonneg (fun p => hf _)
    _ = _ := by rw [Fintype.sum_prod_type]; simp [g]

lemma one_way (hb : Bounded A R) {m : ℕ} (f : X A.k → ℝ) (hf : Loc m f)
    (hp : ∀ x, 0 < f x) :
    av (m+A.r) (fun x => f (A.step x)) ≤ av m f := by
  let g : X A.k → ℝ := fun x => f (A.step x)
  have hg : Loc (m+A.r) g := by
    intro x y h
    exact hf _ _ (cone A 1 m (by simpa using h))
  have ha : 0 < av m f := Finset.expect_pos (fun _ _ => hp _) Finset.univ_nonempty
  by_contra! h
  have hbigger : 1 < av (m+A.r) g / av m f := (one_lt_div ha).mpr h
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (Fintype.card (Box A.k R) : ℝ) hbigger
  rw [div_pow, lt_div_iff₀ (pow_pos ha n)] at hn
  let d := 2*(m+A.r)+1
  have b := domination hb (d*n) (many d n (fun _ => f)) (fun x =>
    Finset.prod_nonneg (fun _ _ => (hp _).le))
  have eq : (fun x => many d n (fun _ => f) (A.step x)) = many d n (fun _ => g) := by
    funext x
    simp only [many, g, space]
  rw [eq, independent (m := m+A.r) (d := d) (n := n) (by unfold d; omega)
      le_rfl (fun _ => g) (fun _ => hg),
    independent (m := m) (d := d) (n := n) (by unfold d; omega)
      le_rfl (fun _ => f) (fun _ => hf)] at b
  simp only [Finset.prod_const, Finset.card_range] at b
  exact (not_lt_of_ge b) hn

lemma stationary (hb : Bounded A R) {m : ℕ} {f : X A.k → ℝ} (hf : Loc m f) :
    av (m+A.r) (fun x => f (A.step x)) = av m f := by
  obtain ⟨C, hC⟩ := (Set.finite_range (fun z : Box A.k m => |f (row z)|)).bddAbove
  have h (x : X A.k) : |f x| ≤ C := by
    have e : f (row (cut m x)) = f x := hf _ _ (fun _ hi => read_cut x hi)
    rw [← e]
    exact hC (Set.mem_range_self (cut m x))
  have u := one_way hb (m := m) (fun x => C+1+f x)
    (fun x y he => by
      show C + 1 + f x = C + 1 + f y
      rw [hf x y he])
    (fun x => by linarith [(abs_le.mp (h x)).1])
  have v := one_way hb (m := m) (fun x => C+1-f x)
    (fun x y he => by
      show C + 1 - f x = C + 1 - f y
      rw [hf x y he])
    (fun x => by linarith [(abs_le.mp (h x)).2])
  unfold av at *
  simp only [Finset.expect_add_distrib, Finset.expect_sub_distrib, Fintype.expect_const] at u v
  linarith

omit [NeZero A.k] in
lemma loc_iter {m : ℕ} {f : X A.k → ℝ} (hf : Loc m f) (t : ℕ) :
    Loc (m + A.r*t) (fun x => f (A.iter t x)) :=
  fun _ _ h => hf _ _ (cone A t m h)

lemma time_av (hb : Bounded A R) {m N : ℕ} {f : X A.k → ℝ} (hf : Loc m f)
    (t : ℕ) (hN : m + A.r*t ≤ N) :
    av N (fun x => f (A.iter t x)) = av N f := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc] at hN
    have h : (fun x => f (A.iter (t+1) x)) = fun x => f (A.iter t (A.step x)) := by
      funext x
      rw [Nat.add_comm t, flow]; rfl
    rw [h]
    have l := loc_iter (A := A) hf t
    have ll : Loc (m + A.r*t + A.r) (fun x => f (A.iter t (A.step x))) :=
      fun _ _ he => l _ _ (cone A 1 _ (by simpa using he))
    exact (stable ll hN).trans ((stationary hb l).trans
      ((stable l (by omega : m + A.r*t ≤ N)).symm.trans (ih (by omega))))

-- An elementary entropy bound for any two finite observations.
section Information

variable {Ω U V : Type} [Fintype Ω] [Nonempty Ω]

def bit (p : Prop) : ℝ := if p then 1 else 0

lemma bit_nonneg (p : Prop) : 0 ≤ bit p := by unfold bit; split <;> norm_num

def mass (P : Ω → U) (x : Ω) := 𝔼 y, bit (P y = P x)

omit [Nonempty Ω] in
lemma mass_pos (P : Ω → U) (x : Ω) : 0 < mass P x := by
  apply Finset.expect_pos' (fun _ _ => bit_nonneg _)
  exact ⟨x, Finset.mem_univ _, by simp [bit]⟩

lemma mass_le (P : Ω → U) (x : Ω) : mass P x ≤ 1 := by
  apply Finset.expect_le Finset.univ_nonempty
  intro y _
  unfold bit
  split <;> norm_num

def joint (P : Ω → U) (Q : Ω → V) (x : Ω) := (P x, Q x)

lemma ratio_point (P : Ω → U) (Q : Ω → V) (y z : Ω) (a : ℝ) (ha : 0 ≤ a)
    (h : ∀ x, P y = P x → Q z = Q x → 1 ≤ a) :
    (𝔼 x, bit (P y = P x) * bit (Q z = Q x) / mass (joint P Q) x) ≤ a := by
  by_cases hex : ∃ w, P y = P w ∧ Q z = Q w
  · obtain ⟨w, hw, hw'⟩ := hex
    apply le_trans _ (h w hw hw')
    have pt (x : Ω) :
        bit (P y = P x) * bit (Q z = Q x) / mass (joint P Q) x =
          bit (joint P Q x = joint P Q w) / mass (joint P Q) w := by
      rw [hw, hw']
      by_cases he : joint P Q x = joint P Q w
      · have hm : mass (joint P Q) x = mass (joint P Q) w := by unfold mass; rw [he]
        have ep : P x = P w := congrArg Prod.fst he
        have eq : Q x = Q w := congrArg Prod.snd he
        simp [bit, he, ep, eq, hm]
      · have hn : ¬(P w = P x ∧ Q w = Q x) :=
          fun e => he (Prod.ext e.1.symm e.2.symm)
        rw [show bit (joint P Q x = joint P Q w) = 0 by simp [bit, he]]
        by_cases ep : P w = P x
        · simp [bit, show Q w ≠ Q x from fun eq => hn ⟨ep,eq⟩]
        · simp [bit, ep]
    simp_rw [pt]
    rw [← Finset.expect_div]
    exact le_of_eq (div_self (mass_pos (joint P Q) w).ne')
  · apply Finset.expect_le Finset.univ_nonempty
    intro x _
    by_cases ep : P y = P x
    · have eq : Q z ≠ Q x := fun eq => hex ⟨x, ep, eq⟩
      simpa [bit, eq] using ha
    · simpa [bit, ep] using ha

lemma ratio (P : Ω → U) (Q : Ω → V) (g : Ω → Ω → ℝ)
    (hg : ∀ y z, 0 ≤ g y z)
    (h : ∀ x y z, P y = P x → Q z = Q x → 1 ≤ g y z) :
    (𝔼 x, mass P x * mass Q x / mass (joint P Q) x) ≤ 𝔼 y, 𝔼 z, g y z := by
  let F (x y z : Ω) := bit (P y = P x) * bit (Q z = Q x) / mass (joint P Q) x
  have hF (x : Ω) : mass P x * mass Q x / mass (joint P Q) x = 𝔼 y, 𝔼 z, F x y z := by
    unfold F mass
    rw [Fintype.expect_mul_expect]
    simp only [Finset.expect_div]
  simp_rw [hF]
  rw [Finset.expect_comm]
  apply Finset.expect_le_expect
  intro y _
  rw [Finset.expect_comm]
  exact Finset.expect_le_expect (fun z _ => ratio_point P Q y z _ (hg y z)
    (fun x => h x y z))

def info (P : Ω → U) := 𝔼 x, -Real.log (mass P x)

lemma info_bound (P : Ω → U) (Q : Ω → V) (g : Ω → Ω → ℝ)
    (hg : ∀ y z, 0 ≤ g y z)
    (h : ∀ x y z, P y = P x → Q z = Q x → 1 ≤ g y z)
    (c : ℝ) (hc : 0 < c) (havg : (𝔼 y, 𝔼 z, g y z) ≤ c) :
    info (joint P Q) ≤ info P + info Q + Real.log c := by
  let r := fun x => mass P x * mass Q x / mass (joint P Q) x
  have hr : (𝔼 x, r x / c) ≤ 1 := by
    rw [← Finset.expect_div, div_le_iff₀ hc, one_mul]
    exact (ratio P Q g hg h).trans havg
  have hp (x : Ω) : -Real.log (mass (joint P Q) x) ≤
      -Real.log (mass P x) + -Real.log (mass Q x) + Real.log c + (r x / c - 1) := by
    have p := mass_pos P x
    have q := mass_pos Q x
    have j := mass_pos (joint P Q) x
    have l := Real.log_le_sub_one_of_pos (show 0 < r x / c by unfold r; positivity)
    unfold r at *
    rw [Real.log_div (div_pos (mul_pos p q) j).ne' hc.ne',
      Real.log_div (mul_pos p q).ne' j.ne', Real.log_mul p.ne' q.ne'] at l
    linarith
  have a := Finset.expect_le_expect (s := Finset.univ) (fun x _ => hp x)
  simp only [Finset.expect_add_distrib, Finset.expect_sub_distrib, Fintype.expect_const] at a
  unfold info
  linarith

end Information


-- Compactness supplies one unit of spatial growth in a fixed amount of time.
lemma cont_cut (k n : ℕ) : Continuous (cut (k := k) n) :=
  continuous_pi (fun _ => continuous_apply _)

lemma cont_step (A : CA) : Continuous A.step := by
  apply continuous_pi
  intro i
  exact (continuous_of_discreteTopology (f := A.f)).comp
    (continuous_pi (fun j => continuous_apply (i - A.r + j.val)))

lemma iter_fun (A : CA) (t : ℕ) : A.iter t = A.step^[t] := by
  induction t with
  | zero => rfl
  | succ t ih =>
    funext x
    rw [Function.iterate_succ_apply', ← ih]; rfl

lemma detect {B : Type} [TopologicalSpace B] [T2Space B]
    (G : ℕ → X k → B) (hc : ∀ t, Continuous (G t))
    (he : ∀ x y, (∀ t, G t x = G t y) → x = y) (m : ℕ) :
    ∃ L : ℕ, ∀ x y, (∀ t, t ≤ L → G t x = G t y) → W m x y := by
  let S (n : ℕ) : Set (X k × X k) :=
    {p | cut m p.1 ≠ cut m p.2} ∩
      ⋂ t : ℕ, ⋂ _ : t ≤ n, {p | G t p.1 = G t p.2}
  have hs (n : ℕ) (p : X k × X k) : p ∈ S n ↔
      ¬ W m p.1 p.2 ∧ (∀ t, t ≤ n → G t p.1 = G t p.2) := by
    simp only [S, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter, ne_eq, cut_iff]
  have cl (n : ℕ) : IsClosed (S n) := by
    apply IsClosed.inter
    · exact (isClosed_discrete {p : Box k m × Box k m | p.1 ≠ p.2}).preimage
        (((cont_cut k m).comp continuous_fst).prodMk ((cont_cut k m).comp continuous_snd))
    · exact isClosed_iInter (fun t => isClosed_iInter (fun _ =>
        isClosed_eq ((hc t).comp continuous_fst) ((hc t).comp continuous_snd)))
  by_contra h
  have hn (n : ℕ) : (S n).Nonempty := by
    by_contra e
    apply h
    refine ⟨n, fun x y hxy => ?_⟩
    by_contra hw
    exact e ⟨(x,y), (hs n _).mpr ⟨hw,hxy⟩⟩
  have hd (n : ℕ) : S (n+1) ⊆ S n := by
    intro p hp
    obtain ⟨a,b⟩ := (hs _ _).mp hp
    exact (hs _ _).mpr ⟨a, fun t ht => b t (by omega)⟩
  obtain ⟨p, hp⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    S hd hn (cl 0).isCompact cl
  have ha (n : ℕ) := (hs n p).mp (Set.mem_iInter.mp hp n)
  have eq := he p.1 p.2 (fun t => (ha t).2 t le_rfl)
  exact (ha 0).1 (fun i _ => congrFun eq i)

def Gain (A : CA) (R L : ℕ) : Prop :=
  ∀ x y, (∀ t, t ≤ 2*L → W R (A.iter t x) (A.iter t y)) →
    W (R+1) (A.iter L x) (A.iter L y)

lemma gain_of_inverse (inv : X A.k → X A.k) (hc : Continuous inv)
    (hl : ∀ x, inv (A.step x) = x)
    (he : ∀ x y : X A.k, (∀ t : ℕ, ∀ i : ℤ, i.natAbs ≤ R →
      A.iter t x i = A.iter t y i ∧ inv^[t] x i = inv^[t] y i) → x = y) :
    ∃ L, Gain A R L := by
  let G := fun t (x : X A.k) => (cut R (A.iter t x), cut R (inv^[t] x))
  have cg (t : ℕ) : Continuous (G t) := by
    unfold G
    rw [iter_fun]
    exact ((cont_cut _ R).comp ((cont_step A).iterate t)).prodMk
      ((cont_cut _ R).comp (hc.iterate t))
  have eg : ∀ x y, (∀ t, G t x = G t y) → x = y := by
    intro x y h
    apply he
    intro t i hi
    exact ⟨cut_iff.mp (congrArg Prod.fst (h t)) i hi,
      cut_iff.mp (congrArg Prod.snd (h t)) i hi⟩
  obtain ⟨L, hL⟩ := detect G cg eg (R+1)
  refine ⟨L, fun x y h => hL _ _ ?_⟩
  intro t ht
  have back (z : X A.k) : inv^[t] (A.iter L z) = A.iter (L-t) z := by
    have eq : A.iter L z = A.step^[t] (A.iter (L-t) z) := by
      rw [← iter_fun, ← flow, Nat.sub_add_cancel ht]
    rw [eq]
    exact (show Function.LeftInverse inv A.step from hl).iterate t _
  apply Prod.ext
  · change cut R (A.iter t (A.iter L x)) = cut R (A.iter t (A.iter L y))
    rw [← flow, ← flow]
    exact cut_iff.mpr (h _ (by omega))
  · change cut R (inv^[t] (A.iter L x)) = cut R (inv^[t] (A.iter L y))
    rw [back, back]
    exact cut_iff.mpr (h _ (by omega))

lemma gain_positive
    (he : ∀ x y : X A.k, (∀ t, W R (A.iter t x) (A.iter t y)) → x = y) :
    Bounded A R ∧ ∃ L, Gain A R L := by
  constructor
  · intro x y e w
    apply he
    intro t
    cases t with
    | zero => exact w
    | succ t =>
      rw [Nat.add_comm t, flow, flow]
      change W R (A.iter t (A.step x)) (A.iter t (A.step y))
      rw [e]
      exact fun _ _ => rfl
  · let G := fun t (x : X A.k) => cut R (A.iter t x)
    have cg (t : ℕ) : Continuous (G t) := by
      unfold G
      rw [iter_fun]
      exact (cont_cut _ R).comp ((cont_step A).iterate t)
    obtain ⟨L, hL⟩ := detect G cg
      (fun x y h => he x y (fun t => cut_iff.mp (h t))) (R+1)
    refine ⟨L, fun x y h => hL _ _ ?_⟩
    intro t ht
    unfold G
    rw [← flow, ← flow]
    exact cut_iff.mpr (h _ (by omega))

omit [NeZero A.k] in
lemma grow {L : ℕ} (hg : Gain A R L) (w : ℕ) (x y : X A.k)
    (h : ∀ t, t ≤ 2*L*w → W R (A.iter t x) (A.iter t y)) :
    W (R+w) (A.iter (L*w) x) (A.iter (L*w) y) := by
  induction w generalizing x y with
  | zero => simpa using h 0 (by simp)
  | succ w ih =>
    rw [Nat.mul_succ] at h
    have mid (t : ℕ) (ht : t ≤ 2*L) :
        W (R+w) (A.iter t (A.iter (L*w) x)) (A.iter t (A.iter (L*w) y)) := by
      rw [← flow, ← flow, Nat.add_comm (L*w), flow, flow]
      apply ih
      intro j hj
      rw [← flow, ← flow]
      exact h _ (by omega)
    intro i hi
    let d := max (-(w : ℤ)) (min (w : ℤ) i)
    have hd : -(w : ℤ) ≤ d ∧ d ≤ (w : ℤ) := by unfold d; omega
    have q : (i-d).natAbs ≤ R+1 := by unfold d; omega
    have a := hg (sh d (A.iter (L*w) x)) (sh d (A.iter (L*w) y)) (by
      intro t ht
      rw [move, move]
      intro j hj
      exact mid t ht (d+j) (by omega)) (i-d) q
    rw [move, move] at a
    unfold sh at a
    rw [show d+(i-d) = i by omega, ← flow, ← flow, ← Nat.mul_succ] at a
    exact a


-- The entropy of a trace can be evaluated on any sufficiently large ring.
def obs (A : CA) (R n : ℕ) (x : X A.k) : Fin n → Box A.k R :=
  fun t => cut R (A.iter t.val x)

omit [NeZero A.k] in
lemma obs_iff {n : ℕ} {x y : X A.k} :
    obs A R n x = obs A R n y ↔ ∀ t, t < n → W R (A.iter t x) (A.iter t y) := by
  constructor
  · intro h t ht
    exact cut_iff.mp (congrFun h ⟨t,ht⟩)
  · intro h
    funext t
    exact cut_iff.mpr (h t.val t.isLt)

lemma obs_loc (A : CA) (R n : ℕ) {x y : X A.k} (h : W (R+A.r*n) x y) :
    obs A R n x = obs A R n y := by
  apply obs_iff.mpr
  intro t ht
  have a := Nat.mul_le_mul_left A.r ht.le
  exact cone A t R (fun i hi => h i (by omega))

def sample (A : CA) (R n a N : ℕ) (x : Box A.k N) := obs A R n (A.iter a (row x))

def H (A : CA) (R n : ℕ) := info (sample A R n 0 (R+A.r*n))

lemma sample_info (hb : Bounded A R) (n a N : ℕ) (hN : R+A.r*n+A.r*a ≤ N) :
    info (sample A R n a N) = H A R n := by
  let m := R+A.r*n
  let B := obs A R n
  let p := fun x => av m (fun y => bit (B y = B x))
  have dist (f : X A.k → ℝ) (hf : Loc m f) :
      av N (fun y => f (A.iter a y)) = av m f :=
    (time_av hb hf a hN).trans (stable hf (by unfold m; omega))
  have hm (x : Box A.k N) :
      mass (sample A R n a N) x = p (A.iter a (row x)) := by
    apply dist (fun y => bit (B y = B (A.iter a (row x))))
    intro y z hy
    exact congrArg (fun v => bit (v = B (A.iter a (row x)))) (obs_loc A R n hy)
  have hp : Loc m (fun x => -Real.log (p x)) := by
    intro x y h
    have hxy : B x = B y := obs_loc A R n h
    unfold p
    simp only [hxy]
  unfold info
  simp_rw [hm]
  exact dist _ hp

omit [NeZero A.k] in
lemma joint_info (a b N : ℕ) :
    info (joint (sample A R a 0 N) (sample A R b a N)) =
      info (sample A R (a+b) 0 N) := by
  have h (x y : Box A.k N) :
      joint (sample A R a 0 N) (sample A R b a N) y =
        joint (sample A R a 0 N) (sample A R b a N) x ↔
      sample A R (a+b) 0 N y = sample A R (a+b) 0 N x := by
    simp only [joint, Prod.mk.injEq, sample, CA.iter, obs_iff]
    constructor
    · rintro ⟨h₁,h₂⟩ t ht
      by_cases e : t < a
      · exact h₁ t e
      · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt e)
        rw [flow, flow]
        exact h₂ j (by omega)
    · intro h₁
      refine ⟨fun t ht => h₁ t (by omega), ?_⟩
      intro t ht
      rw [← flow, ← flow]
      exact h₁ _ (by omega)
  unfold info mass
  apply Finset.expect_congr rfl
  intro x _
  simp_rw [h x]

lemma bound (hb : Bounded A R) (a b N : ℕ) (hN : R+A.r*(a+b) ≤ N)
    (g : Box A.k N → Box A.k N → ℝ) (hg : ∀ y z, 0 ≤ g y z)
    (h : ∀ x y z, sample A R a 0 N y = sample A R a 0 N x →
      sample A R b a N z = sample A R b a N x → 1 ≤ g y z)
    (c : ℝ) (hc : 0 < c) (havg : (𝔼 y, 𝔼 z, g y z) ≤ c) :
    H A R (a+b) ≤ H A R a + H A R b + Real.log c := by
  have q := info_bound (sample A R a 0 N) (sample A R b a N) g hg h c hc havg
  rw [joint_info, sample_info hb (a+b) 0 N (by simpa using hN),
      sample_info hb a 0 N (by rw [Nat.mul_add] at hN; rw [Nat.mul_zero]; omega),
      sample_info hb b a N (by rw [Nat.mul_add] at hN; omega)] at q
  exact q

lemma sub (hb : Bounded A R) : Subadditive (H A R) := by
  intro a b
  have h := bound hb a b _ le_rfl (fun _ _ => 1) (by intros; norm_num)
    (by intros; exact le_rfl) 1 one_pos (by simp only [Fintype.expect_const, le_refl])
  simpa using h

lemma lower (A : CA) [NeZero A.k] (R : ℕ) :
    BddBelow (Set.range fun n => H A R n / (n : ℝ)) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨n,rfl⟩
  apply div_nonneg _ (Nat.cast_nonneg n)
  exact Finset.expect_nonneg (fun x _ =>
    neg_nonneg.mpr (Real.log_nonpos (mass_pos _ x).le (mass_le _ x)))

-- Penalize a simultaneous occurrence by a factor of one half.
def hit (m : ℕ) (u x : X k) := bit (W m x u)

omit [NeZero k] in
lemma hit_loc (m : ℕ) (u : X k) : Loc m (hit m u) := by
  intro x y h
  unfold hit
  simp only [← cut_iff, cut_iff.mpr h]

omit [NeZero k] in
lemma hit_pos (m : ℕ) (u : X k) : 0 < av m (hit m u) := by
  apply Finset.expect_pos' (fun _ _ => bit_nonneg _)
  refine ⟨cut m u, Finset.mem_univ _, ?_⟩
  have h : W m (row (cut m u)) u := fun _ hi => read_cut u hi
  simp [bit, h]

def cost (m : ℕ) (u : X k) := 1 - av m (hit m u) * av m (hit m u) / 2

lemma cost_range (m : ℕ) (u : X k) : 0 < cost m u ∧ cost m u < 1 := by
  have hp := hit_pos m u
  have hl : av m (hit m u) ≤ 1 := by
    apply Finset.expect_le Finset.univ_nonempty
    intro x _
    unfold hit bit
    split <;> norm_num
  unfold cost
  constructor
  · nlinarith [mul_self_le_mul_self hp.le hl]
  · nlinarith [mul_pos hp hp]

def test (m d q : ℕ) (u x y : X k) :=
  ∏ j ∈ Finset.range q,
    (1 - hit m u (sh (d*j : ℕ) x) * hit m u (sh (d*j : ℕ) y) / 2)

omit [NeZero k] in
lemma test_nn (m d q : ℕ) (u x y : X k) : 0 ≤ test m d q u x y := by
  apply Finset.prod_nonneg
  intro j _
  unfold hit bit
  split <;> split <;> norm_num

omit [NeZero k] in
lemma test_loc {m d q : ℕ} (hd : 2*m < d) (u : X k)
    {x y z v : X k} (hx : W (d*q) x z) (hy : W (d*q) y v) :
    test m d q u x y = test m d q u z v := by
  apply Finset.prod_congr rfl
  intro j hj
  have a : d*(j+1) ≤ d*q := Nat.mul_le_mul_left d (Finset.mem_range.mp hj)
  rw [Nat.mul_succ] at a
  have h {s t : X k} (e : W (d*q) s t) :
      hit m u (sh (d*j : ℕ) s) = hit m u (sh (d*j : ℕ) t) :=
    hit_loc m u _ _ (fun i hi => e ((d*j : ℕ)+i) (by omega))
  rw [h hx, h hy]

lemma test_av {m d q N : ℕ} (hd : 2*m < d) (hn : d*q ≤ N) (u : X k) :
    av N (fun x => av N (test m d q u x)) = cost m u ^ q := by
  let p := av m (hit m u)
  let f := fun z => 1 - hit m u z * p / 2
  have hf : Loc m f := by
    intro x y h
    unfold f
    rw [hit_loc m u x y h]
  have hin (x : X k) : av N (test m d q u x) = many d q (fun _ => f) x := by
    let g := fun (j : ℕ) (z : X k) => 1 - hit m u (sh (d*j : ℕ) x) * hit m u z / 2
    have hg (j : ℕ) : Loc m (g j) := by
      intro y z he
      unfold g
      rw [hit_loc m u y z he]
    change av N (many d q g) = _
    rw [independent hd hn g hg]
    apply Finset.prod_congr rfl
    intro j _
    unfold g f p av
    rw [Finset.expect_sub_distrib, Fintype.expect_const, ← Finset.expect_div,
      ← Finset.mul_expect]
  simp_rw [hin]
  rw [independent hd hn _ (fun _ => hf), Finset.prod_const, Finset.card_range]
  have e : av m f = cost m u := by
    unfold f p cost av
    rw [Finset.expect_sub_distrib, Fintype.expect_const, ← Finset.expect_div,
      ← Finset.expect_mul]
  rw [e]

lemma shifted_test (hb : Bounded A R) {m d q N : ℕ} (hd : 2*m < d)
    (s : ℕ) (hn : d*q + A.r*s ≤ N) (u : X A.k) :
    av N (fun x => av N (fun y => test m d q u (A.iter s x) (A.iter s y))) =
    cost m u ^ q := by
  have hin (x : X A.k) : av N (fun y => test m d q u (A.iter s x) (A.iter s y)) =
      av N (test m d q u (A.iter s x)) :=
    time_av hb (f := test m d q u (A.iter s x))
      (fun _ _ he => test_loc hd u (fun _ _ => rfl) he) s hn
  simp_rw [hin]
  have hout : Loc (d*q) (fun x => av N (test m d q u x)) := by
    intro x y h
    exact av_congr N (fun z => test_loc hd u h (fun _ _ => rfl))
  exact (time_av hb hout s hn).trans (test_av hd (by omega) u)


lemma loss (hb : Bounded A R) {L : ℕ} (hg : Gain A R L) {m d q n : ℕ}
    (hd : 2*m < d) (hn : 2*L*(d*q) < n) (u : X A.k)
    (bad : ¬ ∃ x, W m x u ∧ W m (A.iter n x) u) :
    H A R (n+n) ≤ H A R n + H A R n + (q : ℝ) * Real.log (cost m u) := by
  let s := L*(d*q)
  let N := R+A.r*(n+n) + (d*q + A.r*s)
  let g (y z : Box A.k N) :=
    test m d q u (A.iter s (row y)) (A.iter s (A.iter n (row z)))
  have he (x y : X A.k) (h : obs A R n x = obs A R n y) :
      W (d*q) (A.iter s x) (A.iter s y) := by
    intro i hi
    exact grow hg (d*q) x y (fun t ht => obs_iff.mp h t (by omega)) i (by omega)
  have ok (x y z : Box A.k N) (a : sample A R n 0 N y = sample A R n 0 N x)
      (b : sample A R n n N z = sample A R n n N x) : 1 ≤ g y z := by
    unfold g
    rw [test_loc hd u (he (row y) (row x) a)
      (he (A.iter n (row z)) (A.iter n (row x)) b)]
    apply le_of_eq
    symm
    apply Finset.prod_eq_one
    intro j _
    have e : sh (d*j : ℕ) (A.iter s (A.iter n (row x))) =
        A.iter n (sh (d*j : ℕ) (A.iter s (row x))) := by
      rw [move, ← flow, ← flow, Nat.add_comm n]
    rw [e]
    let v := sh (d*j : ℕ) (A.iter s (row x))
    change 1 - hit m u v * hit m u (A.iter n v) / 2 = 1
    by_cases hv : W m v u
    · have hv' : ¬ W m (A.iter n v) u := fun e' => bad ⟨v,hv,e'⟩
      simp [hit, bit, hv']
    · simp [hit, bit, hv]
  have havg :
      (𝔼 y : Box A.k N, 𝔼 z : Box A.k N, g y z) = cost m u ^ q := by
    have hinner (x : X A.k) :
        av N (fun w => test m d q u (A.iter s x) (A.iter s (A.iter n w))) =
        av N (fun w => test m d q u (A.iter s x) (A.iter s w)) := by
      have hbase : Loc (d*q) (fun v => test m d q u (A.iter s x) v) := by
        intro v v' hv
        exact test_loc hd u (fun _ _ => rfl) hv
      have hloc : Loc (d*q + A.r*s) (fun w => test m d q u (A.iter s x) (A.iter s w)) :=
        loc_iter hbase s
      have hN : d*q + A.r*s + A.r*n ≤ N := by
        unfold N
        rw [Nat.mul_add]
        omega
      exact time_av hb hloc n hN
    calc
      (𝔼 y : Box A.k N, 𝔼 z : Box A.k N, g y z)
          = av N (fun x : X A.k =>
              av N (fun w => test m d q u (A.iter s x) (A.iter s (A.iter n w)))) := rfl
      _ = av N (fun x : X A.k =>
              av N (fun w => test m d q u (A.iter s x) (A.iter s w))) := by
            apply av_congr
            intro x
            exact hinner x
      _ = cost m u ^ q := shifted_test hb (q := q) (N := N) hd s (by unfold N; omega) u
  have hc := cost_range m u
  have h := bound hb n n N (by unfold N; exact Nat.le_add_right _ _) g (fun _ _ => test_nn ..) ok
    (cost m u ^ q) (pow_pos hc.1 _) (le_of_eq havg)
  rw [Real.log_pow] at h
  exact h

lemma small_gap {F : ℕ → ℝ} (hs : Subadditive F)
    (hl : BddBelow (Set.range fun n => F n / (n : ℝ)))
    (C : ℕ) (hC : 0 < C) (v : ℝ) (hv : v < 0) :
    ∃ T : ℕ, ∀ n ≥ T, ∃ q : ℕ, (C-1)*q < n ∧
      F n + F n + (q : ℝ)*v < F (n+n) := by
  have cp : 0 < (C : ℝ) := by exact_mod_cast hC
  let ε := -v / (4*(C : ℝ))
  have ep : 0 < ε := div_pos (neg_pos.mpr hv) (by positivity)
  have eq : 4*(C : ℝ)*ε = -v := by unfold ε; field_simp
  obtain ⟨T,hT⟩ := eventually_atTop.1
    ((hs.tendsto_lim hl).eventually (gt_mem_nhds (show hs.lim < hs.lim + ε by linarith)))
  refine ⟨max T C, fun n hn => ?_⟩
  have cn : C ≤ n := by omega
  let q := n / C
  have qp : 1 ≤ q := (Nat.le_div_iff_mul_le hC).mpr (by simpa using cn)
  have lo : q*C ≤ n := Nat.div_mul_le_self n C
  have hi : n < q*C+C := Nat.lt_div_mul_add hC
  have cq : C ≤ q*C := by simpa using Nat.mul_le_mul_right C qp
  have bd : (n : ℝ) < (q : ℝ)*C + q*C := by
    exact_mod_cast (by omega : n < q*C+q*C)
  refine ⟨q, ?_, ?_⟩
  · rw [Nat.sub_mul, one_mul, Nat.mul_comm C]
    omega
  · have np : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have a := (div_lt_iff₀ np).mp (hT n (by omega))
    have b := hs.lim_le_div hl (n := n+n) (by omega)
    rw [Nat.cast_add, le_div_iff₀ (by positivity)] at b
    have e := mul_lt_mul_of_pos_right bd ep
    have f : (q : ℝ)*(4*(C : ℝ)*ε) = (q : ℝ)*(-v) := congrArg (fun t => (q : ℝ)*t) eq
    ring_nf at a b e f ⊢
    linarith only [a,b,e,f]

lemma returns (hb : Bounded A R) {L : ℕ} (hg : Gain A R L) (m : ℕ) (u : X A.k) :
    ∃ T : ℕ, ∀ n ≥ T, ∃ x, W m x u ∧ W m (A.iter n x) u := by
  let d := 2*m+1
  have c := cost_range m u
  obtain ⟨T,hT⟩ := small_gap (sub hb) (lower A R) (2*L*d+1)
    (by omega) _ (Real.log_neg c.1 c.2)
  refine ⟨T, fun n hn => ?_⟩
  obtain ⟨q,hq,hl⟩ := hT n hn
  rw [Nat.add_sub_cancel, Nat.mul_assoc (2*L)] at hq
  by_contra bad
  exact hl.not_ge (loss hb hg (d := d) (by unfold d; omega) hq u bad)

end TraceReturns
end

open TraceReturns in
theorem OMA.solution : OMA.R_transitive_ca_mixing_R1.H2 := by
  intro A hk _hr _hw _ht hex m u
  let : NeZero A.k := ⟨by omega⟩
  rcases hex with ⟨R, he⟩ | ⟨inv, hl, hr, R, he⟩
  · obtain ⟨hb, L, hg⟩ := gain_positive (A := A) (R := R) he
    exact returns hb hg m u
  · let e : X A.k ≃ X A.k := ⟨A.step, inv, hl, hr⟩
    have hc : Continuous inv :=
      (e.toHomeomorphOfContinuousClosed (cont_step A) (cont_step A).isClosedMap).symm.continuous
    have hb : Bounded A R := fun _ _ h _ => e.injective h
    obtain ⟨L,hg⟩ := gain_of_inverse (A := A) (R := R) inv hc hl he
    exact returns hb hg m u

