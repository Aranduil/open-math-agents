import OMAReductions.R_oeis_a013588_R1_H1_R1

-- Step oeis-a013588.R1.H1.R1.H2: hypothesis H2 of reduction oeis-a013588.R1.H1.R1
-- Credit: @mjkang-estrella (Claude Opus 5.5, verified with Codex)

/-!
# Gaps in the `{0,1}`-determinant spectrum for `n = 8, 10, 14`

`55`, `319`, `25514` are not determinants of `{0,1}`-matrices of order `8`, `10`, `14`, while
`56`, `320`, `25515` are.  A determinant `t` of order `n` gives a `±1`-matrix of order `m = n + 1`
whose normalised Gram matrix `G` has diagonal `m`, off-diagonal entries `≡ m [ZMOD 4]` and
determinant `4 ^ n * t ^ 2`.  Principal submatrices of `G` are grown one row at a time.  Hadamard's
inequality for the Schur complement discards extensions, and an extension containing an already
refuted principal submatrix (up to a permutation) is discarded too.  The search tree is a
certificate checked by a verified checker in the kernel.
-/

namespace GramCert

/-- Evaluation-forcing application: the kernel turns `n` into a literal. -/
def force {α : Type} (n : ℕ) (f : ℕ → α) : α :=
  match n with
  | 0 => f 0
  | k + 1 => f (k + 1)

def forceI {α : Type} (n : ℤ) (f : ℤ → α) : α :=
  match n with
  | .ofNat k => force k fun k => f (.ofNat k)
  | .negSucc k => force k fun k => f (.negSucc k)

def dot : List ℤ → List ℤ → ℤ
  | x :: xs, y :: ys => Int.add (Int.mul x y) (dot xs ys)
  | _, _ => 0

/-- Tries of column types, oldest coordinate at the root, value at the leaves. -/
inductive Tr
  | nil | leaf (D : ℕ) | br (x : ℤ) (c s : Tr)

inductive Instr
  | F (M N : ℕ) | P | D (w : List ℤ) (d2 M N : ℕ) (p : List ℤ) | E (w : List ℤ) (j : ℕ) (f : List ℕ)

def ieq (a b : ℤ) : Bool :=
  match a, b with
  | .ofNat a, .ofNat b => Nat.beq a b
  | .negSucc a, .negSucc b => Nat.beq a b
  | _, _ => false

/-- `erase w t` removes the leaf at path `w`. -/
def mk (x : ℤ) : Tr → Tr → Tr
  | .nil, s => s
  | c, s => .br x c s

def erase : List ℤ → Tr → Tr
  | [], .leaf _ => .nil
  | y :: w, .br x c s => match ieq x y with
    | true => mk x (erase w c) s
    | false => .br x c (erase (y :: w) s)
  | _, t => t

def leaves (e : Bool) (d Dd Rm M : ℕ) (q : ℤ) : List ℤ → Option Tr
  | [] => some .nil
  | x :: S =>
    match leaves e d Dd Rm M q S with
    | none => none
    | some s =>
      force (Int.natAbs (Int.sub (Int.mul (Int.ofNat d) x) q)) fun z =>
      force (z * z) fun z2 =>
      match (match e with | true => Nat.beq z2 Rm | false => Nat.ble z2 Rm) with
      | false => some s
      | true => force (Dd - z2) fun N => force (N / d) fun D' =>
        match Nat.ble N M, Nat.beq (d * D') N with
        | true, true => some (.br x (.leaf D') s)
        | _, _ => none

/-- all one-step extensions whose scaled value is at least `N` (exactly `N` if `e`). -/
def ext (e : Bool) (S : List ℤ) (d d2 M N : ℕ) : Tr → List ℤ → ℤ → Option Tr
  | .nil, _, _ => some .nil
  | .leaf D, _, q => force (D * d2) fun Dd =>
    match Nat.ble N Dd with
    | false => some .nil
    | true => force (Dd - N) fun Rm => leaves e d Dd Rm M q S
  | .br _ _ _, [], _ => none
  | .br x c s, y :: p, q =>
    forceI (Int.add q (Int.mul x y)) fun q' =>
    match ext e S d d2 M N c p q', ext e S d d2 M N s (y :: p) q with
    | some c', some s' => some (mk x c' s')
    | _, _ => none

def filt (M N : ℕ) : Tr → Option Tr
  | .nil => some .nil
  | .leaf D => match Nat.ble D M with
    | false => none
    | true => match Nat.ble N D with
      | true => some (.leaf D)
      | false => some .nil
  | .br x c s => match filt M N c, filt M N s with
    | some c', some s' => some (mk x c' s')
    | _, _ => none

def nth {α : Type} (z : α) : List α → ℕ → α
  | [], _ => z
  | x :: l, n => match n with
    | 0 => x
    | n + 1 => nth z l n

def leq : List ℤ → List ℤ → Bool
  | [], [] => true
  | x :: l, y :: l' => match ieq x y with
    | true => leq l l'
    | false => false
  | _, _ => false

/-- `r` lists the entries of `b` at the positions `f`. -/
def pick (b : List ℤ) : List ℤ → List ℕ → Bool
  | [], [] => true
  | x :: r, i :: f => match ieq x (nth 0 b i) with
    | true => pick b r f
    | false => false
  | _, _ => false

def chkRows (B : List (List ℤ)) (f0 : List ℕ) : List (List ℤ) → List ℕ → Bool
  | [], [] => true
  | r :: R, i :: f => match pick (nth [] B i) r f0 with
    | true => chkRows B f0 R f
    | false => false
  | _, _ => false

def okIdx (n : ℕ) : List ℕ → Bool
  | [] => true
  | i :: f => match Nat.blt i n && !(f.any (Nat.beq i)) with
    | true => okIdx n f
    | false => false

def chk (B R : List (List ℤ)) (f : List ℕ) : Bool := okIdx B.length f && chkRows B f R f

/-- border a symmetric matrix given by its rows (newest row and column first). -/
def bordR : List ℤ → List (List ℤ) → List (List ℤ)
  | x :: v, r :: A => (x :: r) :: bordR v A
  | _, _ => []

def bord (m : ℤ) (w : List ℤ) (A : List (List ℤ)) : List (List ℤ) := (m :: w) :: bordR w A

def solves (d : ℤ) (p : List ℤ) : List (List ℤ) → List ℤ → Bool
  | [], [] => true
  | r :: A, x :: w => match ieq (dot r p) (Int.mul d x) with
    | true => solves d p A w
    | false => false
  | _, _ => false

structure Frame where
  A : List (List ℤ)
  d : ℕ
  L : Tr

def isNil : Tr → Bool
  | .nil => true
  | _ => false

/-- `N` is a valid cut: everything below `N` violates the determinant bound. -/
def cut (k a M N : ℕ) : Bool :=
  force (M ^ k) fun c => Nat.ble 1 N && Nat.blt ((N - 1) * c) a

def run (m T : ℕ) (S : List ℤ) :
    List Instr → List (List (List ℤ)) → List Frame → Bool
  | _, _, [] => true
  | [], _, _ :: _ => false
  | .F M N :: c, R, ⟨A, d, L⟩ :: s =>
    match Nat.ble (A.length + 2) m && cut (m - A.length - 1) (T * d ^ (m - A.length - 1)) M N, filt M N L with
    | true, some L' => run m T S c R (⟨A, d, L'⟩ :: s)
    | _, _ => false
  | .P :: c, R, ⟨A, _, L⟩ :: s =>
    match isNil L && Nat.blt A.length m with
    | true => run m T S c (A :: R) s
    | false => false
  | .E w j f :: c, R, ⟨A, d, L⟩ :: s =>
    match Nat.beq w.length A.length && chk (bord m w A) (nth [[]] R j) f with
    | true => run m T S c R (⟨A, d, erase (w.reverseAux []) L⟩ :: s)
    | false => false
  | .D w d2 M N p :: c, R, ⟨A, d, L⟩ :: s =>
    match Nat.ble (A.length + 2) m && Nat.ble 1 d2 && Nat.ble N (M + 1) &&
        Nat.beq p.length A.length && Nat.beq w.length A.length &&
        ieq (Int.ofNat d2) (Int.sub (Int.mul (Int.ofNat m) (Int.ofNat d)) (dot w p)) &&
        solves d p A w &&
        cut (m - A.length - 2) (T * d2 ^ (m - A.length - 2) * d ^ (m - A.length - 1)) M N &&
        (!(Nat.beq (m - A.length - 2) 0) || Nat.beq N (T * d)),
      ext (Nat.beq (m - A.length - 2) 0) S d d2 M N L (p.reverseAux []) 0 with
    | true, some L' => run m T S c R (⟨bord m w A, d2, L'⟩ :: ⟨A, d, erase (w.reverseAux []) L⟩ :: s)
    | _, _ => false



/-! ### Linear algebra: Hadamard's bound along symmetric elimination -/
section LA
open Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma sq_det_le {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    A.det ^ 2 ≤ ∏ i, ∑ j, (A i j) ^ 2 := by
  let b := EuclideanSpace.basisFun (Fin m) ℝ
  let v : Fin m → EuclideanSpace ℝ (Fin m) := fun i => WithLp.toLp 2 (A i)
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) = m) := ⟨by simp⟩
  have h := b.toBasis.orientation.abs_volumeForm_apply_le v
  rw [b.toBasis.orientation.volumeForm_robust b rfl] at h
  have hv : b.toBasis.det v = A.det := by
    rw [Module.Basis.det_apply]
    change A.transpose.det = A.det
    exact det_transpose _
  rw [hv] at h
  have hs := pow_le_pow_left₀ (abs_nonneg _) h 2
  simpa only [sq_abs, ← Finset.prod_pow, EuclideanSpace.real_norm_sq_eq, v] using hs

open scoped MatrixOrder ComplexOrder in
lemma det_le_diag {m : ℕ} {H : Matrix (Fin m) (Fin m) ℝ} (hH : H.PosDef) :
    H.det ≤ ∏ i, H i i := by
  obtain ⟨B, hB⟩ := (CStarAlgebra.nonneg_iff_eq_star_mul_self (a := H)).mp
    (Matrix.nonneg_iff_posSemidef.mpr hH.posSemidef)
  have h := sq_det_le Bᵀ
  have e : H.det = Bᵀ.det ^ 2 := by
    rw [hB, det_mul, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, det_transpose]; ring
  rw [e]
  refine h.trans (le_of_eq (Finset.prod_congr rfl fun i _ => ?_))
  rw [hB, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun j _ => by simp [sq]

/-- one step of symmetric elimination at `w`. -/
noncomputable def elim (H : Matrix ι ι ℝ) (w : ι) : Matrix ι ι ℝ := fun u v =>
  if u = w then (if v = w then H w w else 0)
  else if v = w then 0 else H u v - H u w * H w v / H w w

lemma elim_eq (H : Matrix ι ι ℝ) (hs : ∀ u v, H u v = H v u) (w : ι) (hw : H w w ≠ 0) :
    let C : Matrix ι ι ℝ := 1 + replicateCol Unit (fun u => if u = w then 0 else - (H u w / H w w)) *
      replicateRow Unit (Pi.single w (1:ℝ))
    elim H w = C * H * Cᴴ := by
  intro C
  have hC : ∀ u v, C u v = (if u = v then 1 else 0) +
      (if u = w then 0 else - (H u w / H w w)) * (if v = w then 1 else 0) := by
    intro u v
    simp [C, Matrix.mul_apply, Matrix.one_apply, Pi.single_apply]
  have h1 : ∀ u v, (C * H) u v = H u v + (if u = w then 0 else - (H u w / H w w)) * H w v := by
    intro u v
    simp only [Matrix.mul_apply, hC, add_mul, Finset.sum_add_distrib]
    simp [Finset.sum_ite_eq, mul_assoc]
  ext u v
  rw [Matrix.mul_apply]
  simp only [h1, conjTranspose_apply, hC, star_trivial, mul_add, Finset.sum_add_distrib]
  simp only [elim]
  by_cases hu : u = w <;> by_cases hv : v = w
  · subst hu; subst hv; simp
  · subst hu; simp [hv, mul_ite, Finset.sum_ite_eq]; rw [hs v u]; field_simp; ring
  · subst hv; simp [hu, mul_ite, Finset.sum_ite_eq]; field_simp; ring
  · simp [hu, hv, mul_ite, Finset.sum_ite_eq]; rw [hs v w]; field_simp; ring

lemma elim_det_posDef {H : Matrix ι ι ℝ} (hH : H.PosDef) (w : ι) :
    (elim H w).det = H.det ∧ (elim H w).PosDef := by
  have hs : ∀ u v, H u v = H v u := fun u v => by simpa using hH.isHermitian.apply v u
  have hw : H w w ≠ 0 := hH.diag_pos.ne'
  have h := elim_eq H hs w hw
  extract_lets C at h
  have hd : C.det = 1 := by
    simp only [C]
    rw [det_one_add_replicateCol_mul_replicateRow]
    simp
  constructor
  · rw [h, det_mul, det_mul, det_conjTranspose, hd]; simp
  · rw [h]
    exact hH.mul_mul_conjTranspose_same
      (Matrix.vecMul_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr (by rw [hd]; exact isUnit_one)))

/-- State after eliminating the vertices of `l`. -/
structure Inv (g : Matrix ι ι ℝ) (l : List ι) (H : Matrix ι ι ℝ) (d : ℝ) : Prop where
  pd : H.PosDef
  det : H.det = g.det
  offz : ∀ w ∈ l, ∀ u, u ≠ w → H u w = 0
  dprod : (l.map fun w => H w w).prod = d
  proj : ∀ v, v ∉ l → ∃ q : ι → ℝ, (∀ i, i ∉ l → q i = 0) ∧
    ∀ u, g u v - ∑ i, q i * g u i = if u ∈ l then 0 else H u v

namespace Inv
variable {g H : Matrix ι ι ℝ} {l : List ι} {d : ℝ}

lemma symm (h : Inv g l H d) (u v : ι) : H u v = H v u := by
  simpa using h.pd.isHermitian.apply v u

lemma dpos (h : Inv g l H d) : 0 < d := by
  rw [← h.dprod]
  apply List.prod_pos
  intro a ha
  obtain ⟨w, _, rfl⟩ := List.mem_map.mp ha
  exact h.pd.diag_pos

lemma init (hg : g.PosDef) : Inv g [] g 1 :=
  ⟨hg, rfl, by simp, by simp, fun v _ => ⟨0, by simp, by simp⟩⟩

lemma step (h : Inv g l H d) {w : ι} (hw : w ∉ l) : Inv g (w :: l) (elim H w) (d * H w w) := by
  have hp : 0 < H w w := h.pd.diag_pos
  obtain ⟨h1, h2⟩ := elim_det_posDef h.pd w
  refine ⟨h2, h1.trans h.det, ?_, ?_, ?_⟩
  · intro x hx u hu
    rcases List.mem_cons.mp hx with rfl | hx
    · simp [elim, hu]
    · have hxw : x ≠ w := fun e => hw (e ▸ hx)
      have := h.offz x hx u hu
      have h3 := h.offz x hx w hxw.symm
      simp [elim, hxw, this, h3]
  · rw [List.map_cons, List.prod_cons, mul_comm, ← h.dprod]
    congr 1
    · congr 1
      apply List.map_congr_left
      intro x hx
      have hxw : x ≠ w := fun e => hw (e ▸ hx)
      have h3 := h.offz x hx w hxw.symm
      simp [elim, hxw, h3]
    · simp [elim]
  · intro v hv
    obtain ⟨hvw, hvl⟩ : v ≠ w ∧ v ∉ l := by simpa using hv
    obtain ⟨qv, a1, a2⟩ := h.proj v hvl
    obtain ⟨qw, b1, b2⟩ := h.proj w hw
    refine ⟨fun i => qv i + H w v / H w w * ((if i = w then 1 else 0) - qw i), ?_, ?_⟩
    · intro i hi
      obtain ⟨hi1, hi2⟩ : i ≠ w ∧ i ∉ l := by simpa using hi
      simp [a1 i hi2, b1 i hi2, hi1]
    · intro u
      have e : g u v - ∑ i, (qv i + H w v / H w w * ((if i = w then 1 else 0) - qw i)) * g u i
          = (g u v - ∑ i, qv i * g u i) - H w v / H w w * (g u w - ∑ i, qw i * g u i) := by
        have : ∑ i, (qv i + H w v / H w w * ((if i = w then 1 else 0) - qw i)) * g u i
            = ∑ i, qv i * g u i + H w v / H w w * (∑ i, (if i = w then 1 else 0) * g u i - ∑ i, qw i * g u i) := by
          rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => by ring
        rw [this]; simp; ring
      rw [e, a2, b2]
      by_cases hul : u ∈ l
      · simp [hul]
      · by_cases huw : u = w
        · subst huw; simp [hul]; field_simp; ring
        · simp [hul, huw, elim, hvw]; ring

/-- The certified solution vector computes the eliminated column. -/
lemma dot_eq (h : Inv g l H d) (hg : g.PosDef) {w : ι} (hw : w ∉ l) (P : ι → ℝ)
    (hP0 : ∀ i, i ∉ l → P i = 0) (hP : ∀ u ∈ l, ∑ i, P i * g u i = d * g u w) (u : ι) (hu : u ∉ l) :
    ∑ i, P i * g u i = d * (g u w - H u w) := by
  obtain ⟨q, a1, a2⟩ := h.proj w hw
  let c : ι → ℝ := fun i => P i - d * q i
  have hc : ∀ u, ∑ i, c i * g u i = ∑ i, P i * g u i - d * ∑ i, q i * g u i := by
    intro u
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp only [c]; ring
  have hc0 : c = 0 := by
    by_contra hne
    have := hg.dotProduct_mulVec_pos hne
    have hz : star c ⬝ᵥ (g *ᵥ c) = 0 := by
      apply Finset.sum_eq_zero
      intro u _
      by_cases hul : u ∈ l
      · have h1 := a2 u
        rw [if_pos hul] at h1
        have : (g *ᵥ c) u = 0 := by
          change ∑ i, g u i * c i = 0
          simp only [mul_comm (g u _)]
          rw [hc, hP u hul]
          linear_combination d * h1
        rw [this, mul_zero]
      · simp [c, hP0 u hul, a1 u hul]
    exact absurd hz this.ne'
  have h2 := hc u
  rw [hc0] at h2
  have h3 := a2 u
  rw [if_neg hu] at h3
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero] at h2
  linear_combination -h2 - d * h3

end Inv

lemma Inv.bound {m : ℕ} {g H : Matrix (Fin m) (Fin m) ℝ} {l : List (Fin m)} {d : ℝ} (h : Inv g l H d)
    (hl : l.Nodup) {u : Fin m} (hu : u ∉ l) {B : ℝ} (hB : ∀ v, v ∉ l → H v v ≤ B) :
    g.det ≤ d * H u u * B ^ (m - l.length - 1) := by
  have h0 := det_le_diag h.pd
  rw [h.det] at h0
  refine h0.trans ?_
  let s : Finset (Fin m) := (u :: l).toFinset
  have hs : s.card = l.length + 1 := by
    rw [List.toFinset_card_of_nodup (List.nodup_cons.mpr ⟨hu, hl⟩)]; simp
  rw [← Finset.prod_mul_prod_compl s]
  have h1 : ∏ i ∈ s, H i i = d * H u u := by
    rw [List.prod_toFinset _ (List.nodup_cons.mpr ⟨hu, hl⟩), List.map_cons, List.prod_cons, h.dprod, mul_comm]
  rw [h1]
  have h2 : ∏ i ∈ sᶜ, H i i ≤ B ^ (m - l.length - 1) := by
    calc _ ≤ ∏ i ∈ sᶜ, B := by
          apply Finset.prod_le_prod
          · intro i _; exact h.pd.diag_pos.le
          · intro i hi
            apply hB
            simp [s] at hi
            exact hi.2
      _ = _ := by
          rw [Finset.prod_const, Finset.card_compl, hs, Fintype.card_fin, Nat.sub_sub]
  exact mul_le_mul_of_nonneg_left h2 (mul_pos h.dpos h.pd.diag_pos).le

lemma Inv.last {m : ℕ} {g H : Matrix (Fin m) (Fin m) ℝ} {l : List (Fin m)} {d : ℝ} (h : Inv g l H d)
    (hl : l.Nodup) {u : Fin m} (hu : u ∉ l) (hm : m = l.length + 1) :
    g.det = d * H u u := by
  have hn : (u :: l).Nodup := List.nodup_cons.mpr ⟨hu, hl⟩
  have hall : (u :: l).toFinset = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [List.toFinset_card_of_nodup hn, Fintype.card_fin]; simp [← hm]
  have hd : H = Matrix.diagonal fun i => H i i := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · rw [Matrix.diagonal_apply_ne _ hij]
      have hj : j ∈ (u :: l).toFinset := by rw [hall]; simp
      have hi : i ∈ (u :: l).toFinset := by rw [hall]; simp
      rw [List.mem_toFinset, List.mem_cons] at hi hj
      rcases hj with rfl | hj
      · rcases hi with rfl | hi
        · exact absurd rfl hij
        · rw [h.symm]; exact h.offz i hi j (Ne.symm hij)
      · exact h.offz j hj i hij
  rw [← h.det, hd, Matrix.det_diagonal, ← hall, List.prod_toFinset _ hn]
  simp only [Matrix.diagonal_apply_eq]
  rw [List.map_cons, List.prod_cons, h.dprod, mul_comm]

end LA


/-! ### Soundness of the machine -/
section Sound

@[simp] lemma force_eq {α : Type} (n : ℕ) (f : ℕ → α) : force n f = f n := by
  cases n <;> rfl

@[simp] lemma forceI_eq {α : Type} (n : ℤ) (f : ℤ → α) : forceI n f = f n := by
  cases n <;> simp [forceI]

@[simp] lemma ieq_iff (a b : ℤ) : ieq a b = true ↔ a = b := by
  cases a <;> cases b <;> simp [ieq]

@[simp] lemma ieq_false_iff (a b : ℤ) : ieq a b = false ↔ a ≠ b := by
  rw [← Bool.not_eq_true, ieq_iff]

lemma dot_cons (x y : ℤ) (l l' : List ℤ) : dot (x :: l) (y :: l') = x * y + dot l l' := rfl

lemma dot_append (a b : List ℤ) (x y : ℤ) (h : a.length = b.length) :
    dot (a ++ [x]) (b ++ [y]) = dot a b + x * y := by
  induction a generalizing b with
  | nil => cases b with
    | nil => change x * y + 0 = 0 + x * y; ring
    | cons => simp at h
  | cons z a ih => cases b with
    | nil => simp at h
    | cons t b =>
      simp only [List.cons_append, dot_cons]
      rw [ih b (by simpa using h)]; ring

lemma dot_reverse (a b : List ℤ) (h : a.length = b.length) :
    dot a.reverse b.reverse = dot a b := by
  induction a generalizing b with
  | nil => cases b with
    | nil => rfl
    | cons => simp at h
  | cons z a ih => cases b with
    | nil => simp at h
    | cons t b =>
      simp only [List.reverse_cons]
      rw [dot_append _ _ _ _ (by simpa using h), ih b (by simpa using h), dot_cons]; ring

/-- `Mem t w D`: the trie `t` has the value `D` at the path `w`. -/
def Mem : Tr → List ℤ → ℕ → Prop
  | .nil, _, _ => False
  | .leaf D', w, D => w = [] ∧ D' = D
  | .br x c s, w, D => (∃ w', w = x :: w' ∧ Mem c w' D) ∨ Mem s w D

lemma mem_mk (x : ℤ) (c s : Tr) (w : List ℤ) (D : ℕ) : Mem (mk x c s) w D ↔ Mem (.br x c s) w D := by
  cases c <;> simp [mk, Mem]

lemma mem_erase {t : Tr} {w u : List ℤ} {D : ℕ} (h : Mem t u D) (hne : u ≠ w) : Mem (erase w t) u D := by
  induction t generalizing w u with
  | nil => exact h.elim
  | leaf D' =>
    cases w with
    | nil => exact absurd h.1 hne
    | cons => exact h
  | br x c s ihc ihs =>
    cases w with
    | nil => exact h
    | cons y w =>
      simp only [erase]
      split
      · rename_i e
        rw [ieq_iff] at e; subst e
        rw [mem_mk]
        rcases h with ⟨w', rfl, h⟩ | h
        · exact Or.inl ⟨w', rfl, ihc h (fun e => hne (by rw [e]))⟩
        · exact Or.inr h
      · rcases h with ⟨w', rfl, h⟩ | h
        · exact Or.inl ⟨w', rfl, h⟩
        · exact Or.inr (ihs h hne)

lemma filt_spec {M N : ℕ} {t t' : Tr} (h : filt M N t = some t') {u : List ℤ} {D : ℕ} (hm : Mem t u D) :
    D ≤ M ∧ (N ≤ D → Mem t' u D) := by
  induction t generalizing t' u with
  | nil => exact hm.elim
  | leaf D' =>
    obtain ⟨rfl, rfl⟩ := hm
    simp only [filt] at h
    split at h
    · cases h
    · rename_i h1
      refine ⟨Nat.le_of_ble_eq_true h1, fun hN => ?_⟩
      rw [Nat.ble_eq_true_of_le hN] at h
      cases h
      exact ⟨rfl, rfl⟩
  | br x c s ihc ihs =>
    simp only [filt] at h
    split at h
    · rename_i c' s' h1 h2
      cases h
      rw [mem_mk]
      rcases hm with ⟨w', rfl, hm⟩ | hm
      · exact ⟨(ihc h1 hm).1, fun hN => Or.inl ⟨w', rfl, (ihc h1 hm).2 hN⟩⟩
      · exact ⟨(ihs h2 hm).1, fun hN => Or.inr ((ihs h2 hm).2 hN)⟩
    · cases h

lemma leaves_spec {e : Bool} {d Dd Rm M : ℕ} {q : ℤ} {S : List ℤ} {t : Tr}
    (h : leaves e d Dd Rm M q S = some t) {x : ℤ} (hx : x ∈ S) {z2 : ℕ}
    (hz : (z2 : ℤ) = (d * x - q) ^ 2) (hs : if e then z2 = Rm else z2 ≤ Rm) :
    Dd - z2 ≤ M ∧ ∃ D', d * D' = Dd - z2 ∧ Mem t [x] D' := by
  induction S generalizing t with
  | nil => simp at hx
  | cons y S ih =>
    simp only [leaves, force_eq] at h
    split at h
    · cases h
    rename_i s hs'
    rcases List.mem_cons.mp hx with rfl | hx
    · have hz' : ((Int.ofNat d).mul x |>.sub q).natAbs * ((Int.ofNat d).mul x |>.sub q).natAbs = z2 := by
        zify
        rw [hz]
        change |(d:ℤ) * x - q| * |(d:ℤ) * x - q| = _
        rw [abs_mul_abs_self]; ring
      rw [hz'] at h
      cases e
      · have hc : Nat.ble z2 Rm = true := Nat.ble_eq_true_of_le (by simpa using hs)
        rw [hc] at h
        dsimp only at h
        split at h
        · rename_i h1 h2
          cases h
          exact ⟨Nat.le_of_ble_eq_true h1, _, Nat.eq_of_beq_eq_true h2, Or.inl ⟨[], rfl, rfl, rfl⟩⟩
        · cases h
      · have hc : Nat.beq z2 Rm = true := by simpa using hs
        rw [hc] at h
        dsimp only at h
        split at h
        · rename_i h1 h2
          cases h
          exact ⟨Nat.le_of_ble_eq_true h1, _, Nat.eq_of_beq_eq_true h2, Or.inl ⟨[], rfl, rfl, rfl⟩⟩
        · cases h
    · obtain ⟨a, D', b, c⟩ := ih hs' hx
      refine ⟨a, D', b, ?_⟩
      split at h
      · cases h; exact c
      · split at h
        · cases h; exact Or.inr c
        · cases h

lemma ext_spec {e : Bool} {S : List ℤ} {d d2 M N : ℕ} {t t' : Tr} {p : List ℤ} {q : ℤ}
    (h : ext e S d d2 M N t p q = some t') {u : List ℤ} {D : ℕ} (hm : Mem t u D)
    (hl : u.length = p.length) {x : ℤ} (hx : x ∈ S) {Nx : ℕ}
    (hN : (Nx : ℤ) = D * d2 - (d * x - (q + dot u p)) ^ 2)
    (hs : if e then Nx = N else N ≤ Nx) :
    Nx ≤ M ∧ ∃ D', d * D' = Nx ∧ Mem t' (u ++ [x]) D' := by
  induction t generalizing t' u p q with
  | nil => exact hm.elim
  | leaf D' =>
    obtain ⟨rfl, rfl⟩ := hm
    obtain rfl : p = [] := by simpa using hl.symm
    have hq : dot [] [] = 0 := rfl
    rw [hq, add_zero] at hN
    obtain ⟨z2, hz⟩ : ∃ z2 : ℕ, (z2 : ℤ) = (d * x - q) ^ 2 := ⟨_, Int.toNat_of_nonneg (sq_nonneg _)⟩
    rw [← hz] at hN
    have hle : N ≤ D' * d2 := by
      have : N ≤ Nx := by cases e <;> simp at hs <;> omega
      zify at *; nlinarith [Int.natCast_nonneg z2]
    simp only [ext, force_eq] at h
    rw [Nat.ble_eq_true_of_le hle] at h
    dsimp only at h
    have e1 : Nx = D' * d2 - z2 := by zify; push_cast [Nat.sub] at *; omega
    have hz2 : z2 ≤ D' * d2 := by zify; have := Int.natCast_nonneg Nx; linarith
    have := leaves_spec h hx hz (by cases e <;> simp at hs ⊢ <;> omega)
    rw [← e1] at this
    exact this
  | br y c s ihc ihs =>
    cases p with
    | nil => simp [ext] at h
    | cons r p =>
      simp only [ext, forceI_eq] at h
      split at h
      · rename_i c' s' h1 h2
        cases h
        simp only [mem_mk]
        rcases hm with ⟨w', rfl, hm⟩ | hm
        · obtain ⟨a, D', b, k⟩ := ihc h1 hm (by simpa using hl) (by
            rw [hN, dot_cons]
            change _ = _ - (_ - (q + y * r + _)) ^ 2
            ring)
          exact ⟨a, D', b, Or.inl ⟨_, rfl, k⟩⟩
        · obtain ⟨a, D', b, k⟩ := ihs h2 hm hl hN
          exact ⟨a, D', b, Or.inr k⟩
      · cases h

lemma cut_spec {k a M N : ℕ} (h : cut k a M N = true) {X : ℕ} (hX : a ≤ X * M ^ k) : N ≤ X := by
  simp only [cut, force_eq, Bool.and_eq_true] at h
  have h1 := Nat.le_of_ble_eq_true h.1
  have h2 : (N - 1) * M ^ k < a := by simpa [Nat.blt] using h.2
  have h3 := lt_of_mul_lt_mul_right (h2.trans_le hX) (Nat.zero_le _)
  omega

end Sound


section Run
open Matrix

lemma nth_eq {α : Type} (z : α) (l : List α) (i : ℕ) (h : i < l.length) : nth z l i = l[i] := by
  induction l generalizing i with
  | nil => simp at h
  | cons x l ih => cases i with
    | zero => rfl
    | succ i => simpa [nth] using ih i (by simpa using h)

lemma nth_map {α β : Type} (z : β) (z' : α) (f : α → β) (l : List α) (i : ℕ) (h : i < l.length) :
    nth z (l.map f) i = f (nth z' l i) := by
  rw [nth_eq _ _ _ (by simpa using h), nth_eq _ _ _ h, List.getElem_map]

lemma nth_mem {α : Type} (z : α) (l : List α) (i : ℕ) : nth z l i ∈ l ∨ nth z l i = z := by
  by_cases h : i < l.length
  · left; rw [nth_eq _ _ _ h]; exact List.getElem_mem h
  · right
    induction l generalizing i with
    | nil => rfl
    | cons x l ih => cases i with
      | zero => simp at h
      | succ i => exact ih i (by simpa using h)

lemma pick_spec {b r : List ℤ} {f : List ℕ} (h : pick b r f = true) : r = f.map (nth 0 b) := by
  induction r generalizing f with
  | nil => cases f with
    | nil => rfl
    | cons => simp [pick] at h
  | cons x r ih => cases f with
    | nil => simp [pick] at h
    | cons i f =>
      simp only [pick] at h
      split at h
      · rename_i h1
        rw [ieq_iff] at h1
        rw [List.map_cons, ← ih h, h1]
      · cases h

lemma chkRows_spec {B R : List (List ℤ)} {f0 f : List ℕ} (h : chkRows B f0 R f = true) :
    R = f.map (fun i => f0.map (nth 0 (nth [] B i))) := by
  induction R generalizing f with
  | nil => cases f with
    | nil => rfl
    | cons => simp [chkRows] at h
  | cons r R ih => cases f with
    | nil => simp [chkRows] at h
    | cons i f =>
      simp only [chkRows] at h
      split at h
      · rename_i h1
        rw [List.map_cons, ← ih h, ← pick_spec h1]
      · cases h

lemma okIdx_spec {n : ℕ} {f : List ℕ} (h : okIdx n f = true) : f.Nodup ∧ ∀ i ∈ f, i < n := by
  induction f with
  | nil => simp
  | cons i f ih =>
    simp only [okIdx] at h
    split at h
    · rename_i h1
      obtain ⟨a, b⟩ := ih h
      rw [Bool.and_eq_true] at h1
      have h2 : i < n := by simpa [Nat.blt] using h1.1
      have h3 : i ∉ f := by
        intro hi
        have : f.any (Nat.beq i) = true := List.any_eq_true.mpr ⟨i, hi, Nat.beq_refl i⟩
        rw [this] at h1; simp at h1
      exact ⟨List.nodup_cons.mpr ⟨h3, a⟩, by simpa [h2] using b⟩
    · cases h

variable {m : ℕ} (G : Matrix (Fin m) (Fin m) ℤ)

def gram (l : List (Fin m)) : List (List ℤ) := l.map fun u => l.map (G u)

lemma bordR_map (l0 : List (Fin m)) (f : Fin m → ℤ) (k : Fin m → List ℤ) :
    bordR (l0.map f) (l0.map k) = l0.map fun v => f v :: k v := by
  induction l0 with
  | nil => rfl
  | cons a l ih => simp [bordR, ih]

lemma bordR_inj {w : List ℤ} {A B : List (List ℤ)} (h1 : w.length = A.length) (h2 : w.length = B.length)
    (h : bordR w A = bordR w B) : A = B := by
  induction w generalizing A B with
  | nil =>
    rw [List.length_eq_zero_iff.mp h1.symm, List.length_eq_zero_iff.mp h2.symm]
  | cons x w ih =>
    cases A with
    | nil => simp at h1
    | cons a A => cases B with
      | nil => simp at h2
      | cons b B =>
        simp only [bordR, List.cons.injEq, true_and] at h
        rw [h.1, ih (by simpa using h1) (by simpa using h2) h.2]

variable {G}

lemma gram_cons (hm : ∀ u, G u u = m) (hsym : ∀ u v, G u v = G v u) (u : Fin m) (l : List (Fin m)) :
    gram G (u :: l) = bord m (l.map (G u)) (gram G l) := by
  have : l.map (G u) = l.map (fun v => G v u) := List.map_congr_left fun v _ => hsym u v
  simp only [bord, gram, List.map_cons, hm]
  rw [this, bordR_map, ← this]

lemma gram_bord (hm : ∀ u, G u u = m) (hsym : ∀ u v, G u v = G v u) {l' : List (Fin m)}
    {w : List ℤ} {A : List (List ℤ)} (hw : w.length = A.length) (h : gram G l' = bord m w A) :
    ∃ u l, l' = u :: l ∧ gram G l = A ∧ l.map (G u) = w := by
  cases l' with
  | nil => simp [gram, bord] at h
  | cons u l =>
    rw [gram_cons hm hsym] at h
    simp only [bord, List.cons.injEq, true_and] at h
    obtain ⟨h1, h2⟩ := h
    refine ⟨u, l, rfl, ?_, h1⟩
    rw [h1] at h2
    exact bordR_inj (by rw [← h1]; simp [gram]) hw h2

def Fail (G : Matrix (Fin m) (Fin m) ℤ) (A : List (List ℤ)) : Prop :=
  ∀ l : List (Fin m), l.Nodup → gram G l = A → False

lemma chk_fail {l : List (Fin m)} (hl : l.Nodup) {R : List (List ℤ)} {f : List ℕ}
    (h : chk (gram G l) R f = true) (hR : Fail G R) (hne : l ≠ []) : False := by
  obtain ⟨u0, _⟩ := List.exists_mem_of_ne_nil l hne
  rw [chk, Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := okIdx_spec h.1
  have h2' : ∀ i ∈ f, i < l.length := by simpa [gram] using h2
  apply hR (f.map (nth u0 l))
  · refine (List.nodup_map_iff_inj_on h1).mpr ?_
    intro i hi j hj e
    rw [nth_eq _ _ _ (h2' i hi), nth_eq _ _ _ (h2' j hj)] at e
    exact (List.Nodup.getElem_inj_iff hl).mp e
  · rw [chkRows_spec h.2]
    simp only [gram, List.map_map]
    apply List.map_congr_left
    intro i hi
    apply List.map_congr_left
    intro j hj
    simp only [Function.comp]
    rw [nth_map [] u0 _ _ _ (h2' i hi), nth_map 0 u0 _ _ _ (h2' j hj)]

lemma solves_spec {d : ℤ} {p : List ℤ} (l0 : List (Fin m)) (k : Fin m → List ℤ) (f : Fin m → ℤ)
    (h : solves d p (l0.map k) (l0.map f) = true) : ∀ u ∈ l0, dot (k u) p = d * f u := by
  induction l0 with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, solves] at h
    split at h
    · rename_i h1
      rw [ieq_iff] at h1
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact h1
      · exact ih h u hu
    · cases h

lemma exists_vec {l : List (Fin m)} (hl : l.Nodup) (p : List ℤ) (hp : p.length = l.length) :
    ∃ P : Fin m → ℤ, (∀ i, i ∉ l → P i = 0) ∧ ∀ u, ∑ i, P i * G u i = dot (l.map (G u)) p := by
  induction l generalizing p with
  | nil => exact ⟨0, by simp, fun u => by simp [dot]⟩
  | cons a l ih =>
    cases p with
    | nil => simp at hp
    | cons y p =>
      obtain ⟨ha, hl⟩ := List.nodup_cons.mp hl
      obtain ⟨P, h1, h2⟩ := ih hl p (by simpa using hp)
      refine ⟨fun i => P i + if i = a then y else 0, ?_, ?_⟩
      · intro i hi
        obtain ⟨b, c⟩ : i ≠ a ∧ i ∉ l := by simpa using hi
        simp [h1 i c, b]
      · intro u
        simp only [add_mul, Finset.sum_add_distrib, h2, List.map_cons, dot_cons]
        simp; ring

def FrameOK (G : Matrix (Fin m) (Fin m) ℤ) (f : Frame) : Prop :=
  ∀ l : List (Fin m), l.Nodup → gram G l = f.A → ∃ H : Matrix (Fin m) (Fin m) ℝ,
    Inv (G.map (Int.cast : ℤ → ℝ)) l H f.d ∧
    ∀ u, u ∉ l → ∃ D, Mem f.L (l.map (G u)).reverse D ∧ (D : ℝ) = f.d * H u u

/-- Each lower frame is valid as soon as the pattern above it is refuted. -/
def Below (G : Matrix (Fin m) (Fin m) ℤ) : List (List ℤ) → List Frame → Prop
  | _, [] => True
  | A, f :: s => (Fail G A → FrameOK G f) ∧ Below G f.A s

def StackOK (G : Matrix (Fin m) (Fin m) ℤ) : List Frame → Prop
  | [] => True
  | f :: s => FrameOK G f ∧ Below G f.A s

lemma Below.toStack {A : List (List ℤ)} {s : List Frame} (h : Below G A s) (hA : Fail G A) :
    StackOK G s := by
  cases s with
  | nil => trivial
  | cons f s => exact ⟨h.1 hA, h.2⟩

lemma exists_not_mem {l : List (Fin m)} (h : l.length < m) : ∃ u, u ∉ l := by
  by_contra hc
  push Not at hc
  have h1 : l.toFinset = Finset.univ := by ext u; simp [hc u]
  have := List.toFinset_card_le l
  rw [h1, Finset.card_univ, Fintype.card_fin] at this
  omega

variable {T : ℕ} {S : List ℤ} (hm : ∀ u, G u u = m) (hsym : ∀ u v, G u v = G v u)
  (hS : ∀ u v, u ≠ v → G u v ∈ S) (hpd : (G.map (Int.cast : ℤ → ℝ)).PosDef) (hdet : G.det = T)
include hm hsym hS hpd hdet

lemma det_real : (G.map (Int.cast : ℤ → ℝ)).det = T := by
  have := Int.cast_det (R := ℝ) G
  rw [← this, hdet]; simp

lemma push_ok {A : List (List ℤ)} {d d2 M N : ℕ} {L L' : Tr} {w p : List ℤ} (hf : FrameOK G ⟨A, d, L⟩)
    (h1 : A.length + 2 ≤ m) (h3 : N ≤ M + 1) (h4 : p.length = A.length)
    (h5 : w.length = A.length) (h6 : (d2 : ℤ) = m * d - dot w p) (h7 : solves d p A w = true)
    (h8 : cut (m - A.length - 2) (T * d2 ^ (m - A.length - 2) * d ^ (m - A.length - 1)) M N = true)
    (h9 : m - A.length - 2 = 0 → N = T * d)
    (h : ext (Nat.beq (m - A.length - 2) 0) S d d2 M N L (p.reverseAux []) 0 = some L') :
    FrameOK G ⟨bord m w A, d2, L'⟩ := by
  intro l' hl' hg'
  obtain ⟨u0, l, rfl, rfl, rfl⟩ := gram_bord hm hsym h5 hg'
  obtain ⟨hu0, hl⟩ := List.nodup_cons.mp hl'
  obtain ⟨H, hI, hD⟩ := hf l hl rfl
  have hlen : (gram G l).length = l.length := by simp [gram]
  simp only [hlen] at *
  have hd : (0 : ℝ) < d := hI.dpos
  -- the certified dot products
  obtain ⟨P, P0, P1⟩ := exists_vec (G := G) hl p h4
  have hdot : ∀ u, u ∉ l → (dot (l.map (G u)) p : ℝ) = d * (G u u0 - H u u0) := by
    intro u hu
    have := hI.dot_eq hpd hu0 (fun i => (P i : ℝ)) (fun i hi => by simp [P0 i hi]) (by
      intro v hv
      have a := P1 v
      have b := solves_spec l (fun u => l.map (G u)) (G u0) h7 v hv
      rw [b] at a
      rw [hsym u0 v] at a
      simp only [Matrix.map_apply]
      exact_mod_cast a) u hu
    simp only [Matrix.map_apply] at this
    rw [← P1 u]; push_cast; exact this
  have hd2 : (d2 : ℝ) = d * H u0 u0 := by
    have a : (d2 : ℝ) = m * d - dot (l.map (G u0)) p := by exact_mod_cast h6
    rw [a, hdot u0 hu0, hm u0]; push_cast; ring
  have hI' := hI.step hu0
  rw [← hd2] at hI'
  have hd2p : (0 : ℝ) < d2 := hI'.dpos
  refine ⟨elim H u0, hI', ?_⟩
  -- numerators of the new values
  have key : ∀ u, u ∉ u0 :: l → ∃ Nx D : ℕ, Mem L (l.map (G u)).reverse D ∧
      (Nx : ℤ) = D * d2 - (d * G u u0 - (0 + dot (l.map (G u)).reverse (p.reverseAux []))) ^ 2 ∧
      (Nx : ℝ) = d * (d2 * elim H u0 u u) := by
    intro u hu
    obtain ⟨a, b⟩ : u ≠ u0 ∧ u ∉ l := by simpa using hu
    obtain ⟨D, hD1, hD2⟩ := hD u b
    have e1 : dot (l.map (G u)).reverse (p.reverseAux []) = dot (l.map (G u)) p := by
      rw [List.reverseAux_eq, List.append_nil]
      exact dot_reverse _ _ (by simp [h4])
    have hreal : ((D * d2 - (d * G u u0 - (0 + dot (l.map (G u)).reverse (p.reverseAux []))) ^ 2 : ℤ) : ℝ)
        = d * (d2 * elim H u0 u u) := by
      rw [e1]
      push_cast
      rw [hdot u b, hD2, hd2]
      have hp : H u0 u0 ≠ 0 := hI.pd.diag_pos.ne'
      simp only [elim, a, if_false]
      rw [hI.symm u0 u]
      field_simp
      ring
    have hpos : (0 : ℤ) ≤ D * d2 - (d * G u u0 - (0 + dot (l.map (G u)).reverse (p.reverseAux []))) ^ 2 := by
      have : (0 : ℝ) ≤ d * (d2 * elim H u0 u u) := (mul_pos hd (mul_pos hd2p hI'.pd.diag_pos)).le
      rw [← hreal] at this
      exact_mod_cast this
    refine ⟨_, D, hD1, Int.toNat_of_nonneg hpos, ?_⟩
    rw [← hreal]
    exact_mod_cast Int.toNat_of_nonneg hpos
  have spec : ∀ u (hu : u ∉ u0 :: l) (Nx D : ℕ), Mem L (l.map (G u)).reverse D →
      (Nx : ℤ) = D * d2 - (d * G u u0 - (0 + dot (l.map (G u)).reverse (p.reverseAux []))) ^ 2 →
      (if Nat.beq (m - l.length - 2) 0 then Nx = N else N ≤ Nx) →
      Nx ≤ M ∧ ∃ D', d * D' = Nx ∧ Mem L' ((l.map (G u)).reverse ++ [G u u0]) D' := by
    intro u hu Nx D a b c
    have hne : u ≠ u0 := fun e => hu (by simp [e])
    exact ext_spec h a (by simp [List.reverseAux_eq, h4]) (hS u u0 hne) b c
  intro u hu
  obtain ⟨Nx, D, k1, k2, k3⟩ := key u hu
  have goal_of : (if Nat.beq (m - l.length - 2) 0 then Nx = N else N ≤ Nx) →
      ∃ D, Mem L' ((u0 :: l).map (G u)).reverse D ∧ (D : ℝ) = d2 * elim H u0 u u := by
    intro c
    obtain ⟨_, D', e1, e2⟩ := spec u hu Nx D k1 k2 c
    refine ⟨D', by simpa using e2, ?_⟩
    have : (d : ℝ) * D' = d * (d2 * elim H u0 u u) := by rw [← k3]; exact_mod_cast e1
    exact mul_left_cancel₀ hd.ne' this
  apply goal_of
  have hdr := det_real hm hsym hS hpd hdet
  by_cases hk : m - l.length - 2 = 0
  · simp only [hk, Nat.beq_refl, if_true]
    have := hI'.last hl' hu (by simp; omega)
    rw [hdr] at this
    rw [h9 hk]
    have : (Nx : ℝ) = T * d := by rw [k3, this]; ring
    exact_mod_cast this
  · have hb : Nat.beq (m - l.length - 2) 0 = false := by
      rw [← Bool.not_eq_true]; intro e; exact hk (Nat.eq_of_beq_eq_true e)
    rw [hb]
    simp only [Bool.false_eq_true, if_false]
    have hM : ∀ v, v ∉ u0 :: l → elim H u0 v v ≤ M / (d * d2) := by
      intro v hv
      obtain ⟨Nv, D, q1, q2, q3⟩ := key v hv
      have : Nv ≤ M := by
        by_cases hN : N ≤ Nv
        · exact (spec v hv Nv D q1 q2 (by rw [hb]; simpa using hN)).1
        · omega
      rw [le_div_iff₀ (mul_pos hd hd2p)]
      have : (Nv : ℝ) ≤ M := by exact_mod_cast this
      rw [q3] at this
      linarith
    have hB := hI'.bound hl' hu hM
    rw [hdr] at hB
    have hlen2 : m - (u0 :: l).length - 1 = m - l.length - 2 := by simp; omega
    rw [hlen2] at hB
    apply cut_spec h8
    have e3 : m - l.length - 1 = (m - l.length - 2) + 1 := by omega
    rw [e3]
    generalize m - l.length - 2 = k at hB
    have hq : (0 : ℝ) < d2 ^ k * d ^ (k + 1) := by positivity
    have := mul_le_mul_of_nonneg_right hB hq.le
    have e4 : (d2 : ℝ) * elim H u0 u u * (M / (d * d2)) ^ k * (d2 ^ k * d ^ (k + 1)) = Nx * M ^ k := by
      have e5 : ((M : ℝ) / (d * d2)) ^ k * (d * d2) ^ k = M ^ k := by
        rw [← mul_pow, div_mul_cancel₀ _ (mul_pos hd hd2p).ne']
      rw [k3, ← e5]; ring
    rw [e4] at this
    have h' : (T * d2 ^ k * d ^ (k + 1) : ℝ) ≤ Nx * M ^ k := by linarith
    exact_mod_cast h'

lemma filt_ok {A : List (List ℤ)} {d M N : ℕ} {L L' : Tr} (hf : FrameOK G ⟨A, d, L⟩)
    (h1 : A.length + 2 ≤ m) (h2 : cut (m - A.length - 1) (T * d ^ (m - A.length - 1)) M N = true)
    (h : filt M N L = some L') : FrameOK G ⟨A, d, L'⟩ := by
  intro l hl hg
  obtain ⟨H, hI, hD⟩ := hf l hl hg
  obtain rfl : gram G l = A := hg
  have hlen : (gram G l).length = l.length := by simp [gram]
  simp only [hlen] at *
  have hd : (0 : ℝ) < d := hI.dpos
  refine ⟨H, hI, fun u hu => ?_⟩
  obtain ⟨D, k1, k2⟩ := hD u hu
  refine ⟨D, (filt_spec h k1).2 ?_, k2⟩
  apply cut_spec h2
  have hM : ∀ v, v ∉ l → H v v ≤ M / d := by
    intro v hv
    obtain ⟨Dv, q1, q2⟩ := hD v hv
    rw [le_div_iff₀ hd, mul_comm, ← q2]
    exact_mod_cast (filt_spec h q1).1
  have hB := hI.bound hl hu hM
  rw [det_real hm hsym hS hpd hdet, ← k2] at hB
  generalize m - l.length - 1 = k at hB
  have hq : (0 : ℝ) < d ^ k := by positivity
  have := mul_le_mul_of_nonneg_right hB hq.le
  have e4 : (D : ℝ) * (M / d) ^ k * d ^ k = D * M ^ k := by
    rw [div_pow]; field_simp
  rw [e4] at this
  exact_mod_cast this

theorem run_sound : ∀ (c : List Instr) (R : List (List (List ℤ))) (s : List Frame),
    run m T S c R s = true → (∀ A ∈ R, Fail G A) → StackOK G s → (∃ f ∈ s, f.A = []) → False := by
  intro c
  induction c with
  | nil =>
    intro R s h _ _ he
    cases s with
    | nil => simp at he
    | cons f s => simp [run] at h
  | cons i c ih =>
    intro R s h hR hs he
    cases s with
    | nil => simp at he
    | cons f s =>
      obtain ⟨A, d, L⟩ := f
      obtain ⟨hf, hb⟩ := hs
      cases i with
      | F M N =>
        simp only [run] at h
        split at h
        · rename_i L' h1 h2
          rw [Bool.and_eq_true] at h1
          refine ih R _ h hR ⟨filt_ok hm hsym hS hpd hdet hf (Nat.le_of_ble_eq_true h1.1) h1.2 h2, hb⟩ ?_
          simpa using he
        · cases h
      | P =>
        simp only [run] at h
        split at h
        · rename_i h1
          rw [Bool.and_eq_true] at h1
          have hA : Fail G A := by
            intro l hl hg
            have hlen : l.length < m := by
              have : A.length < m := by simpa [Nat.blt] using h1.2
              rw [← hg] at this; simpa [gram] using this
            obtain ⟨u, hu⟩ := exists_not_mem hlen
            obtain ⟨H, _, hD⟩ := hf l hl hg
            obtain ⟨D, k, _⟩ := hD u hu
            have h2 := h1.1
            cases L with
            | nil => exact k
            | leaf => simp [isNil] at h2
            | br => simp [isNil] at h2
          by_cases hA0 : A = []
          · subst hA0; exact hA [] List.nodup_nil rfl
          · refine ih (A :: R) s h ?_ (hb.toStack hA) ?_
            · intro B hB
              rcases List.mem_cons.mp hB with rfl | hB
              · exact hA
              · exact hR B hB
            · obtain ⟨f, hf1, hf2⟩ := he
              rcases List.mem_cons.mp hf1 with rfl | hf1
              · exact absurd hf2 hA0
              · exact ⟨f, hf1, hf2⟩
        · cases h
      | E w j f =>
        simp only [run] at h
        split at h
        · rename_i h1
          rw [Bool.and_eq_true] at h1
          refine ih R _ h hR ⟨?_, hb⟩ (by simpa using he)
          intro l hl hg
          obtain ⟨H, hI, hD⟩ := hf l hl hg
          refine ⟨H, hI, fun u hu => ?_⟩
          obtain ⟨D, k1, k2⟩ := hD u hu
          refine ⟨D, mem_erase k1 ?_, k2⟩
          rw [List.reverseAux_eq, List.append_nil]
          intro e
          have e := List.reverse_injective e
          have hg2 : gram G (u :: l) = bord m w A := by
            rw [gram_cons hm hsym, e]; congr 1
          have h2 := h1.2
          rw [← hg2] at h2
          refine chk_fail (List.nodup_cons.mpr ⟨hu, hl⟩) h2 ?_ (by simp)
          rcases nth_mem [[]] R j with h3 | h3
          · exact hR _ h3
          · rw [h3]
            intro l _ hl2
            cases l with
            | nil => simp [gram] at hl2
            | cons => simp [gram] at hl2
        · cases h
      | D w d2 M N p =>
        simp only [run] at h
        split at h
        · rename_i L' h1 h2
          simp only [Bool.and_eq_true, ieq_iff] at h1
          obtain ⟨⟨⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩, a8⟩, a9⟩ := h1
          have hchild := push_ok hm hsym hS hpd hdet hf (Nat.le_of_ble_eq_true a1) (Nat.le_of_ble_eq_true a3)
            (Nat.eq_of_beq_eq_true a4) (Nat.eq_of_beq_eq_true a5) a6 a7 a8 (by
              intro hk
              rw [hk] at a9
              simpa using a9) h2
          refine ih R _ h hR ⟨hchild, ?_, hb⟩ ?_
          · intro hF l hl hg
            obtain ⟨H, hI, hD⟩ := hf l hl hg
            refine ⟨H, hI, fun u hu => ?_⟩
            obtain ⟨D, k1, k2⟩ := hD u hu
            refine ⟨D, mem_erase k1 ?_, k2⟩
            rw [List.reverseAux_eq, List.append_nil]
            intro e
            have e := List.reverse_injective e
            refine hF (u :: l) (List.nodup_cons.mpr ⟨hu, hl⟩) ?_
            rw [gram_cons hm hsym, e]; congr 1
          · obtain ⟨f, hf1, hf2⟩ := he
            rcases List.mem_cons.mp hf1 with rfl | hf1
            · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, hf2⟩
            · exact ⟨f, by simp [hf1], hf2⟩
        · cases h

theorem no_gram {c : List Instr} (h : run m T S c [] [⟨[], 1, .leaf m⟩] = true) : False := by
  refine run_sound hm hsym hS hpd hdet c [] _ h (by simp) ⟨?_, trivial⟩ ⟨_, List.mem_cons_self, rfl⟩
  intro l hl hg
  obtain rfl : l = [] := by
    cases l with
    | nil => rfl
    | cons => simp [gram] at hg
  refine ⟨_, by simpa using Inv.init hpd, fun u _ => ⟨m, ⟨rfl, rfl⟩, ?_⟩⟩
  simp [hm]

end Run


section Final
open Matrix

/-- Border a `{0,1}`-matrix to a `±1`-matrix. -/
lemma border {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (hM : ∀ i j, M i j = 0 ∨ M i j = 1) :
    ∃ B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ,
      (∀ i j, B i j = 1 ∨ B i j = -1) ∧ B.det ^ 2 = (2 ^ n * M.det) ^ 2 := by
  let B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
    Fin.cons (fun _ => 1) (fun i => Fin.cons 1 (fun j => 1 - 2 * M i j))
  let B' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
    Fin.cons (fun _ => 1) (fun i => Fin.cons 0 (fun j => (-2) * M i j))
  refine ⟨B, ?_, ?_⟩
  · intro i j
    refine Fin.cases ?_ (fun i => ?_) i
    · left; rfl
    · refine Fin.cases ?_ (fun j => ?_) j
      · left; rfl
      · change 1 - 2 * M i j = 1 ∨ 1 - 2 * M i j = -1
        rcases hM i j with h | h <;> simp [h]
  · have h1 : B'.det = B.det := by
      apply Matrix.det_eq_of_forall_row_eq_smul_add_const (Fin.cons 0 fun _ => -1) 0 rfl
      intro i j
      refine Fin.cases ?_ (fun i => ?_) i
      · change (1 : ℤ) = 1 + 0 * _; ring
      · refine Fin.cases ?_ (fun j => ?_) j
        · change (0 : ℤ) = 1 + -1 * 1; ring
        · change -2 * M i j = 1 - 2 * M i j + -1 * 1; ring
    have h2 : B'.det = (-2) ^ n * M.det := by
      rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
      have : ∀ i : Fin n, B' i.succ 0 = 0 := fun i => rfl
      simp only [this, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
      have h3 : B'.submatrix (Fin.succAbove 0) Fin.succ = (-2 : ℤ) • M := by
        ext i j; rfl
      rw [h3, Matrix.det_smul, Fintype.card_fin]
      change (-1) ^ 0 * 1 * _ = _
      ring
    rw [← h1, h2, mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm n 2, pow_mul, pow_mul]
    norm_num

/-- parity bookkeeping: the product of the entries of a `±1` row. -/
lemma mod4_aux {ι : Type} (s : Finset ι) (a b : ι → ℤ) (ha : ∀ i, a i = 1 ∨ a i = -1)
    (hb : ∀ i, b i = 1 ∨ b i = -1) :
    (4 : ℤ) ∣ (∏ i ∈ s, a i) * (∏ i ∈ s, b i) * 2 - 2 - 2 * (∑ i ∈ s, a i * b i - s.card) + 4 * 0 ∧
    ((∏ i ∈ s, a i) = 1 ∨ (∏ i ∈ s, a i) = -1) ∧ ((∏ i ∈ s, b i) = 1 ∨ (∏ i ∈ s, b i) = -1) ∧
    (4 : ℤ) ∣ (∏ i ∈ s, a i) * (∏ i ∈ s, b i) - 1 - (∑ i ∈ s, a i * b i - s.card) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    obtain ⟨_, h2, h3, h4⟩ := ih
    rw [Finset.prod_insert hx, Finset.prod_insert hx, Finset.sum_insert hx, Finset.card_insert_of_notMem hx]
    generalize ∑ i ∈ s, a i * b i = q at *
    push_cast
    rcases ha x with e1 | e1 <;> rcases hb x with e2 | e2 <;> rcases h2 with e3 | e3 <;>
      rcases h3 with e4 | e4 <;> simp only [e1, e2, e3, e4] at * <;> refine ⟨?_, by simp, by simp, ?_⟩ <;> omega

/-- A `{0,1}`-determinant `t` produces a normalised Gram matrix with determinant `4 ^ n * t ^ 2`. -/
lemma gram_of_det {n : ℕ} (hn : Even n) {t : ℕ} (ht : 0 < t) (M : Matrix (Fin n) (Fin n) ℤ)
    (hM : ∀ i j, M i j = 0 ∨ M i j = 1) (hd : M.det = t) :
    ∃ G : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ, (∀ u, G u u = (n + 1 : ℕ)) ∧ (∀ u v, G u v = G v u) ∧
      (∀ u v, u ≠ v → (4 : ℤ) ∣ G u v - (n + 1 : ℕ) ∧ |G u v| < (n + 1 : ℕ)) ∧
      (G.map (Int.cast : ℤ → ℝ)).PosDef ∧ G.det = ((4 ^ n * t ^ 2 : ℕ) : ℤ) := by
  obtain ⟨B, hB, hBd⟩ := border M hM
  obtain ⟨n2, hn2⟩ := hn
  let ε : Fin (n + 1) → ℤ := fun i => ∏ k, B i k
  have hε : ∀ i, ε i = 1 ∨ ε i = -1 := fun i =>
    (mod4_aux Finset.univ (B i) (B i) (hB i) (hB i)).2.1
  let C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ := Matrix.diagonal ε * B
  have hCe : ∀ i j, C i j = ε i * B i j := fun i j => by simp [C, Matrix.diagonal_mul]
  have hεd : (∏ i, ε i) ^ 2 = 1 := by
    rw [← Finset.prod_pow]
    exact Finset.prod_eq_one fun i _ => by rcases hε i with h | h <;> simp [h]
  have hCd : C.det ^ 2 = 4 ^ n * t ^ 2 := by
    simp only [C]
    rw [Matrix.det_mul, Matrix.det_diagonal, mul_pow, hεd, one_mul, hBd, hd, mul_pow, ← pow_mul, mul_comm n 2, pow_mul]
    norm_num
  have hC0 : C.det ≠ 0 := by
    intro h
    rw [h] at hCd
    have : (0 : ℤ) < 4 ^ n * t ^ 2 := by positivity
    simp at hCd; omega
  let G := C * Cᵀ
  have hGe : ∀ u v, G u v = ε u * ε v * ∑ k, B u k * B v k := by
    intro u v
    simp only [G, Matrix.mul_apply, Matrix.transpose_apply, hCe, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hdiag : ∀ u, G u u = (n + 1 : ℕ) := by
    intro u
    have h1 : ∀ k, B u k * B u k = 1 := fun k => by rcases hB u k with h | h <;> simp [h]
    have h2 : ε u * ε u = 1 := by rcases hε u with h | h <;> simp [h]
    rw [hGe, h2]; simp [h1]
  have hsym : ∀ u v, G u v = G v u := by
    intro u v
    rw [hGe, hGe, mul_comm (ε u)]
    congr 1
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hpd : (G.map (Int.cast : ℤ → ℝ)).PosDef := by
    let CR : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := C.map (Int.cast : ℤ → ℝ)
    have e : G.map (Int.cast : ℤ → ℝ) = CR * CRᴴ := by
      ext i j
      simp [G, CR, Matrix.mul_apply]
    rw [e]
    apply Matrix.PosDef.mul_conjTranspose_self
    apply Matrix.vecMul_injective_iff_isUnit.mpr
    rw [Matrix.isUnit_iff_isUnit_det]
    have : CR.det = (C.det : ℝ) := by simp only [CR]; exact (Int.cast_det C).symm
    rw [this]
    exact (Int.cast_ne_zero.mpr hC0).isUnit
  refine ⟨G, hdiag, hsym, ?_, hpd, ?_⟩
  · intro u v huv
    constructor
    · obtain ⟨-, h1, h2, h3⟩ := mod4_aux Finset.univ (B u) (B v) (hB u) (hB v)
      rw [hGe]
      simp only [Finset.card_univ, Fintype.card_fin] at h3
      change (4 : ℤ) ∣ ε u * ε v - 1 - _ at h3
      have h4 : (2 : ℤ) ∣ (n + 1 : ℕ) - ∑ k, B u k * B v k := by
        rcases hε u with a | a <;> rcases hε v with b | b <;> rw [a, b] at h3 <;> omega
      rcases hε u with a | a <;> rcases hε v with b | b <;> rw [a, b] at h3 ⊢ <;> omega
    · have hu := hdiag u
      have hv := hdiag v
      -- a 2×2 principal minor is positive
      have key : ∀ s : ℤ, s = 1 ∨ s = -1 → 0 < 2 * ((n + 1 : ℕ) : ℤ) + 2 * s * G u v := by
        intro s hs
        have hx : (Pi.single u (1 : ℝ) + (s : ℝ) • Pi.single v (1 : ℝ) : Fin (n + 1) → ℝ) ≠ 0 := by
          intro h
          have := congrFun h u
          simp [huv] at this
        have := hpd.dotProduct_mulVec_pos hx
        simp only [star_trivial, add_dotProduct, smul_dotProduct, Matrix.mulVec_add, Matrix.mulVec_smul,
          dotProduct_add, dotProduct_smul, Matrix.mulVec_single_one, single_one_dotProduct,
          Matrix.col_apply, Matrix.map_apply, smul_eq_mul, hsym v u, hu, hv] at this
        have h' : (0 : ℝ) < ((n + 1 : ℕ) + s * G u v + s * (G u v + s * (n + 1 : ℕ)) : ℤ) := by
          push_cast at this ⊢; linarith
        have h'' := Int.cast_pos.mp h'
        rcases hs with rfl | rfl <;> linarith
      rw [abs_lt]
      constructor
      · have := key 1 (Or.inl rfl); linarith
      · have := key (-1) (Or.inr rfl); linarith
  · simp only [G]
    rw [Matrix.det_mul, Matrix.det_transpose, ← sq, hCd]; push_cast; ring

/-- Not a `{0,1}`-determinant, from an accepted certificate. -/
theorem not_det {n t : ℕ} (hn : Even n) (ht : 0 < t) {S : List ℤ} {c : List Instr}
    (hS : ∀ x ∈ Finset.Ioo (-((n + 1 : ℕ) : ℤ)) (n + 1 : ℕ), (4 : ℤ) ∣ x - (n + 1 : ℕ) → x ∈ S)
    (h : run (n + 1) (4 ^ n * t ^ 2) S c [] [⟨[], 1, .leaf (n + 1)⟩] = true) :
    ¬ ∃ M : Matrix (Fin n) (Fin n) ℤ, (∀ i j, M i j = 0 ∨ M i j = 1) ∧ M.det = t := by
  rintro ⟨M, hM, hd⟩
  obtain ⟨G, h1, h2, h3, h4, h5⟩ := gram_of_det hn ht M hM hd
  refine no_gram h1 h2 (fun u v huv => ?_) h4 h5 h
  obtain ⟨a, b⟩ := h3 u v huv
  exact hS _ (Finset.mem_Ioo.mpr (abs_lt.mp b)) a

/-- Determinants of explicit matrices by a triangular factorisation certificate. -/
lemma det_of_lu {n : ℕ} (M L U : Matrix (Fin n) (Fin n) ℤ) (D : ℤ) (hLU : L * M = U)
    (hL : ∀ i j, i < j → L i j = 0) (hU : ∀ i j, j < i → U i j = 0)
    (h0 : ∏ i, L i i ≠ 0) (hD : ∏ i, U i i = D * ∏ i, L i i) : M.det = D := by
  have h1 : L.det = ∏ i, L i i := Matrix.det_of_lowerTriangular L fun i j h => hL i j h
  have h2 : U.det = ∏ i, U i i := Matrix.det_of_upperTriangular fun i j h => hU i j h
  have := congrArg Matrix.det hLU
  rw [Matrix.det_mul, h1, h2, hD, mul_comm] at this
  exact mul_right_cancel₀ h0 this

end Final


def ent (r : List (List ℤ)) (i j : ℕ) : ℤ := (r.getD i []).getD j 0

def ofRows (n : ℕ) (r : List (List ℤ)) : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => ent r i j

def M14 : List (List ℤ) := [[1, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 1, 1], [0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 1, 1, 1], [1, 1, 0, 0, 1, 0, 0, 0, 1, 1, 0, 1, 1, 0], [0, 1, 1, 0, 0, 0, 1, 0, 1, 1, 1, 0, 1, 0], [1, 1, 1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 0, 1], [0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 1, 0, 0], [0, 0, 0, 1, 1, 1, 1, 1, 0, 1, 0, 0, 1, 0], [1, 1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0], [0, 0, 1, 1, 0, 0, 0, 1, 1, 1, 0, 1, 0, 1], [0, 1, 0, 1, 1, 0, 1, 0, 1, 0, 0, 0, 0, 1], [1, 0, 0, 1, 0, 1, 1, 0, 0, 1, 1, 1, 0, 1], [0, 0, 1, 0, 1, 1, 1, 0, 1, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 1, 1, 1, 1], [1, 0, 1, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0]]
def L14 : List (List ℤ) := [[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [-1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [-1, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, -1, -1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0], [1, -1, 0, 2, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0], [-1, -3, -2, 0, 2, 2, 0, 1, 0, 0, 0, 0, 0, 0], [11, 1, 14, 8, -10, 2, -4, -15, 16, 0, 0, 0, 0, 0], [6, -1, -14, -8, 10, -2, -13, -2, 1, 17, 0, 0, 0, 0], [-2, -5, -6, 0, 6, 2, -5, -2, 1, 5, 4, 0, 0, 0], [-2, -1, 2, 0, -2, 2, 1, 2, -1, -3, 0, 2, 0, 0], [2, 3, 0, 0, 0, -2, -1, -2, 1, 1, 0, -2, 2, 0], [-14, -17, 8, 8, -12, 18, 21, 18, -17, -23, -8, 12, -14, 8]]
def U14 : List (List ℤ) := [[1, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 1, 1], [0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 1, 1, 1], [0, 0, -1, -1, 1, -2, -1, -1, 0, 1, 0, 0, -1, -2], [0, 0, 0, -1, 0, -1, 1, 0, 1, 1, 1, -1, 0, -1], [0, 0, 0, 0, 1, 0, -2, 0, -2, 0, 0, 0, -2, 0], [0, 0, 0, 0, 0, 1, 0, 2, 0, 0, 2, -1, -2, 0], [0, 0, 0, 0, 0, 0, 4, 1, 3, 2, 1, -1, 3, -1], [0, 0, 0, 0, 0, 0, 0, 4, -1, 0, 4, -2, -6, -2], [0, 0, 0, 0, 0, 0, 0, 0, 51, 24, 0, 18, 30, 18], [0, 0, 0, 0, 0, 0, 0, 0, 0, -24, 0, -18, -30, 33], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, -6, -18, 9], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, -9], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 9], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -105]]

set_option maxRecDepth 100000 in
theorem att14 : ∃ M : Matrix (Fin 14) (Fin 14) ℤ, (∀ i j, M i j = 0 ∨ M i j = 1) ∧ M.det = 25515 := by
  refine ⟨ofRows 14 M14, ?_, ?_⟩
  · have h : ∀ i j : Fin 14, ent M14 i j = 0 ∨ ent M14 i j = 1 := by decide +kernel
    exact h
  · have h1 : ∀ i j : Fin 14, ∑ k : Fin 14, ent L14 i k * ent M14 k j = ent U14 i j := by decide +kernel
    have h2 : ∀ i j : Fin 14, i < j → ent L14 i j = 0 := by decide +kernel
    have h3 : ∀ i j : Fin 14, j < i → ent U14 i j = 0 := by decide +kernel
    have h4 : ∏ i : Fin 14, ent L14 i i ≠ 0 := by decide +kernel
    have h5 : ∏ i : Fin 14, ent U14 i i = 25515 * ∏ i : Fin 14, ent L14 i i := by decide +kernel
    exact det_of_lu (ofRows 14 M14) (ofRows 14 L14) (ofRows 14 U14) _
      (Matrix.ext fun i j => (Matrix.mul_apply).trans (h1 i j)) h2 h3 h4 h5


def M10 : List (List ℤ) := [[1, 1, 1, 0, 1, 1, 0, 0, 1, 0], [0, 1, 0, 0, 1, 0, 1, 0, 1, 1], [0, 1, 1, 0, 0, 1, 0, 1, 0, 1], [1, 1, 0, 1, 0, 1, 1, 0, 0, 0], [0, 0, 0, 0, 1, 1, 1, 1, 1, 0], [1, 0, 0, 1, 1, 0, 0, 1, 0, 1], [1, 0, 1, 0, 0, 0, 1, 1, 1, 1], [0, 0, 1, 1, 1, 0, 1, 0, 0, 0], [0, 1, 1, 1, 0, 0, 0, 1, 1, 0], [0, 0, 0, 1, 0, 1, 0, 0, 1, 1]]
def L10 : List (List ℤ) := [[1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0], [0, -1, 1, 0, 0, 0, 0, 0, 0, 0], [-1, -1, 1, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0], [0, 1, 0, -1, -2, 1, 0, 0, 0, 0], [-3, 2, 0, 1, 2, -1, 3, 0, 0, 0], [7, -2, -8, 3, -2, -7, -3, 4, 0, 0], [11, -6, -24, -1, 14, -11, 1, -8, 20, 0], [-1, 2, 2, -1, -2, 1, 1, 0, -2, 2]]
def U10 : List (List ℤ) := [[1, 1, 1, 0, 1, 1, 0, 0, 1, 0], [0, 1, 0, 0, 1, 0, 1, 0, 1, 1], [0, 0, 1, 0, -1, 1, -1, 1, -1, 0], [0, 0, 0, 1, -2, 1, 0, 1, -2, 0], [0, 0, 0, 0, 1, 1, 1, 1, 1, 0], [0, 0, 0, 0, 0, -3, -2, -1, -1, 2], [0, 0, 0, 0, 0, 0, 8, 4, 4, 4], [0, 0, 0, 0, 0, 0, 0, -20, 0, -20], [0, 0, 0, 0, 0, 0, 0, 0, 40, -40], [0, 0, 0, 0, 0, 0, 0, 0, 0, 8]]

set_option maxRecDepth 100000 in
theorem att10 : ∃ M : Matrix (Fin 10) (Fin 10) ℤ, (∀ i j, M i j = 0 ∨ M i j = 1) ∧ M.det = 320 := by
  refine ⟨ofRows 10 M10, ?_, ?_⟩
  · have h : ∀ i j : Fin 10, ent M10 i j = 0 ∨ ent M10 i j = 1 := by decide +kernel
    exact h
  · have h1 : ∀ i j : Fin 10, ∑ k : Fin 10, ent L10 i k * ent M10 k j = ent U10 i j := by decide +kernel
    have h2 : ∀ i j : Fin 10, i < j → ent L10 i j = 0 := by decide +kernel
    have h3 : ∀ i j : Fin 10, j < i → ent U10 i j = 0 := by decide +kernel
    have h4 : ∏ i : Fin 10, ent L10 i i ≠ 0 := by decide +kernel
    have h5 : ∏ i : Fin 10, ent U10 i i = 320 * ∏ i : Fin 10, ent L10 i i := by decide +kernel
    exact det_of_lu (ofRows 10 M10) (ofRows 10 L10) (ofRows 10 U10) _
      (Matrix.ext fun i j => (Matrix.mul_apply).trans (h1 i j)) h2 h3 h4 h5


def M8 : List (List ℤ) := [[1, 0, 0, 1, 1, 1, 0, 0], [0, 1, 0, 1, 0, 1, 1, 0], [0, 0, 1, 1, 1, 0, 1, 1], [1, 1, 1, 1, 0, 0, 0, 1], [1, 1, 0, 0, 1, 0, 1, 1], [1, 0, 1, 0, 0, 1, 1, 0], [0, 1, 1, 0, 1, 1, 0, 0], [0, 0, 0, 0, 0, 1, 0, 1]]
def L8 : List (List ℤ) := [[1, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0], [-1, -1, -1, 1, 0, 0, 0, 0], [0, 0, 1, -1, 1, 0, 0, 0], [0, 1, 0, -1, 0, 1, 0, 0], [1, -1, -1, 1, -1, -1, 1, 0], [-1, -1, 1, 1, 1, -1, -1, 4]]
def U8 : List (List ℤ) := [[1, 0, 0, 1, 1, 1, 0, 0], [0, 1, 0, 1, 0, 1, 1, 0], [0, 0, 1, 1, 1, 0, 1, 1], [0, 0, 0, -2, -2, -2, -2, 0], [0, 0, 0, 0, 2, 0, 2, 1], [0, 0, 0, 0, 0, 2, 2, -1], [0, 0, 0, 0, 0, 0, -4, -1], [0, 0, 0, 0, 0, 0, 0, 7]]

set_option maxRecDepth 100000 in
theorem att8 : ∃ M : Matrix (Fin 8) (Fin 8) ℤ, (∀ i j, M i j = 0 ∨ M i j = 1) ∧ M.det = 56 := by
  refine ⟨ofRows 8 M8, ?_, ?_⟩
  · have h : ∀ i j : Fin 8, ent M8 i j = 0 ∨ ent M8 i j = 1 := by decide +kernel
    exact h
  · have h1 : ∀ i j : Fin 8, ∑ k : Fin 8, ent L8 i k * ent M8 k j = ent U8 i j := by decide +kernel
    have h2 : ∀ i j : Fin 8, i < j → ent L8 i j = 0 := by decide +kernel
    have h3 : ∀ i j : Fin 8, j < i → ent U8 i j = 0 := by decide +kernel
    have h4 : ∏ i : Fin 8, ent L8 i i ≠ 0 := by decide +kernel
    have h5 : ∏ i : Fin 8, ent U8 i i = 56 * ∏ i : Fin 8, ent L8 i i := by decide +kernel
    exact det_of_lu (ofRows 8 M8) (ofRows 8 L8) (ofRows 8 U8) _
      (Matrix.ext fun i j => (Matrix.mul_apply).trans (h1 i j)) h2 h3 h4 h5


def c9_0 : List Instr := [.D [] 9 80 46 [], .D [1] 80 6336 3842 [1], .D [1,1] 704 491520 313259 [8,8], .D [1,1,1] 6144 37486592 24738286 [64,64,64], .D [1,1,1,1] 53248 2818572288 1904725981 [512,512,512,512], .D [1,1,1,1,1] 458752 209379655680 143681941960 [4096,4096,4096,4096,4096], .D [1,1,1,1,1,1] 3932160 15393162788864 10657726464000 [32768,32768,32768,32768,32768,32768], .D [1,1,1,1,1,1,1] 33554432 1121501860331520 779536564224000 [262144,262144,262144,262144,262144,262144,262144], .P, .F 28311552 27534223, .D [1,1,1,1,1,1,-3] 28311552 791648371998720 779536564224000 [393216,393216,393216,393216,393216,393216,-1572864], .P, .E [1,1,1,1,1,-3,1] 0 [0,1,2,3,4,5,7,6], .E [1,1,1,1,-3,1,1] 0 [0,1,2,3,4,6,7,5], .E [1,1,1,-3,1,1,1] 0 [0,1,2,3,5,6,7,4], .E [1,1,-3,1,1,1,1] 0 [0,1,2,4,5,6,7,3], .E [1,-3,1,1,1,1,1] 0 [0,1,3,4,5,6,7,2], .E [-3,1,1,1,1,1,1] 0 [0,2,3,4,5,6,7,1], .P, .F 3342336 3734746, .P, .F 393216 492291, .P, .F 46080 62656, .P, .F 5376 7635, .P, .F 624 881, .P, .F 72 95, .P, .P]
def c9 : List Instr := c9_0
set_option maxRecDepth 100000 in
theorem run9 : run 9 198246400 [-7, -3, 1, 5] c9 [] [⟨[], 1, .leaf 9⟩] = true := by decide +kernel

def c11_0 : List Instr := [.D [] 11 120 49 [], .D [-1] 120 14256 6342 [-1], .D [-1,-1] 1296 1658880 815008 [-12,-12], .D [-1,-1,-1] 13824 188116992 103193059 [-144,-144,-144], .D [-1,-1,-1,-1] 145152 20639121408 12812760919 [-1728,-1728,-1728,-1728], .D [-1,-1,-1,-1,-1] 1492992 2167107747840 1548831966836 [-20736,-20736,-20736,-20736,-20736], .D [-1,-1,-1,-1,-1,-1] 14929920 213986410758144 180063240192000 [-248832,-248832,-248832,-248832,-248832,-248832], .D [-1,-1,-1,-1,-1,-1,-1] 143327232 19972065004093440 18287957625900304 [-2985984,-2985984,-2985984,-2985984,-2985984,-2985984,-2985984], .D [3,-1,-1,-1,-1,-1,-1,-1] 1337720832 1752976676930715648 1672738524182347776 [23887872,-23887872,-23887872,-23887872,-23887872,-23887872,-23887872,-23887872], .D [3,3,-1,-1,-1,-1,-1,-1,-1] 12230590464 147250040862180114432 142740354063560343552 [191102976,191102976,-191102976,-191102976,-191102976,-191102976,-191102976,-191102976,-191102976], .P, .D [-1,-1,3,-1,-1,-1,-1,-1,-1] 12230590464 147250040862180114432 142740354063560343552 [-191102976,-191102976,191102976,-254803968,-254803968,-254803968,-254803968,-254803968,-254803968], .P, .E [-1,-1,-1,3,-1,-1,-1,-1,-1] 0 [0,1,2,4,3,5,6,7,8,9], .E [-1,-1,-1,-1,3,-1,-1,-1,-1] 0 [0,1,2,5,3,4,6,7,8,9], .E [-1,-1,-1,-1,-1,3,-1,-1,-1] 0 [0,1,2,6,3,4,5,7,8,9], .E [-1,-1,-1,-1,-1,-1,3,-1,-1] 0 [0,1,2,7,3,4,5,6,8,9], .E [-1,-1,-1,-1,-1,-1,-1,3,-1] 0 [0,1,2,8,3,4,5,6,7,9], .E [-1,-1,-1,-1,-1,-1,-1,-1,3] 0 [0,1,2,9,3,4,5,6,7,8], .D [-1,-1,3,3,-1,-1,-1,-1,-1] 11975786496 143159761949341777920 142740354063560343552 [-95551488,-95551488,318504960,318504960,-127401984,-127401984,-127401984,-127401984,-127401984], .P, .E [-1,-1,3,-1,3,-1,-1,-1,-1] 0 [0,1,2,3,5,4,6,7,8,9], .E [-1,-1,-1,3,3,-1,-1,-1,-1] 0 [0,1,2,4,5,3,6,7,8,9], .E [-1,-1,3,-1,-1,3,-1,-1,-1] 0 [0,1,2,3,6,4,5,7,8,9], .E [-1,-1,-1,3,-1,3,-1,-1,-1] 0 [0,1,2,4,6,3,5,7,8,9], .E [-1,-1,-1,-1,3,3,-1,-1,-1] 0 [0,1,2,5,6,3,4,7,8,9], .E [-1,-1,3,-1,-1,-1,3,-1,-1] 0 [0,1,2,3,7,4,5,6,8,9], .E [-1,-1,-1,3,-1,-1,3,-1,-1] 0 [0,1,2,4,7,3,5,6,8,9], .E [-1,-1,-1,-1,3,-1,3,-1,-1] 0 [0,1,2,5,7,3,4,6,8,9], .E [-1,-1,-1,-1,-1,3,3,-1,-1] 0 [0,1,2,6,7,3,4,5,8,9], .E [-1,-1,3,-1,-1,-1,-1,3,-1] 0 [0,1,2,3,8,4,5,6,7,9], .E [-1,-1,-1,3,-1,-1,-1,3,-1] 0 [0,1,2,4,8,3,5,6,7,9], .E [-1,-1,-1,-1,3,-1,-1,3,-1] 0 [0,1,2,5,8,3,4,6,7,9], .E [-1,-1,-1,-1,-1,3,-1,3,-1] 0 [0,1,2,6,8,3,4,5,7,9], .E [-1,-1,-1,-1,-1,-1,3,3,-1] 0 [0,1,2,7,8,3,4,5,6,9], .E [-1,-1,3,-1,-1,-1,-1,-1,3] 0 [0,1,2,3,9,4,5,6,7,8], .E [-1,-1,-1,3,-1,-1,-1,-1,3] 0 [0,1,2,4,9,3,5,6,7,8], .E [-1,-1,-1,-1,3,-1,-1,-1,3] 0 [0,1,2,5,9,3,4,6,7,8], .E [-1,-1,-1,-1,-1,3,-1,-1,3] 0 [0,1,2,6,9,3,4,5,7,8], .E [-1,-1,-1,-1,-1,-1,3,-1,3] 0 [0,1,2,7,9,3,4,5,6,8], .E [-1,-1,-1,-1,-1,-1,-1,3,3] 0 [0,1,2,8,9,3,4,5,6,7], .P, .E [-1,3,-1,-1,-1,-1,-1,-1] 0 [0,2,1,3,4,5,6,7,8], .E [-1,-1,3,-1,-1,-1,-1,-1] 0 [0,3,1,2,4,5,6,7,8], .E [-1,-1,-1,3,-1,-1,-1,-1] 0 [0,4,1,2,3,5,6,7,8], .E [-1,-1,-1,-1,3,-1,-1,-1] 0 [0,5,1,2,3,4,6,7,8], .E [-1,-1,-1,-1,-1,3,-1,-1] 0 [0,6,1,2,3,4,5,7,8], .E [-1,-1,-1,-1,-1,-1,3,-1] 0 [0,7,1,2,3,4,5,6,8], .E [-1,-1,-1,-1,-1,-1,-1,3] 0 [0,8,1,2,3,4,5,6,7], .F 1289945088 1317335091, .P, .D [3,-1,-1,-1,-1,-1,-1] 143327232 20289081908920320 17720923783495680 [2985984,-1990656,-1990656,-1990656,-1990656,-1990656,-1990656], .E [-1,3,-1,-1,-1,-1,-1,-1] 0 [0,1,3,4,5,6,7,8], .D [-1,-1,3,-1,-1,-1,-1,-1] 1358954496 1817901739039260672 1638601003280667210 [-15925248,-15925248,26542080,-21233664,-21233664,-21233664,-21233664,-21233664], .E [-1,-1,-1,3,-1,-1,-1,-1,-1] 0 [0,1,2,5,6,7,8,9], .D [-1,-1,-1,-1,3,-1,-1,-1,-1] 12683575296 157589958160948396032 145006073969331142656 [-169869312,-169869312,-169869312,-169869312,226492416,-226492416,-226492416,-226492416,-226492416], .P, .E [-1,-1,-1,-1,-1,3,-1,-1,-1] 0 [0,1,2,3,4,6,5,7,8,9], .E [-1,-1,-1,-1,-1,-1,3,-1,-1] 0 [0,1,2,3,4,7,5,6,8,9], .E [-1,-1,-1,-1,-1,-1,-1,3,-1] 0 [0,1,2,3,4,8,5,6,7,9], .E [-1,-1,-1,-1,-1,-1,-1,-1,3] 0 [0,1,2,3,4,9,5,6,7,8], .D [-1,3,3,-1,-1,-1,-1,-1,-1] 12570329088 156974372386882191360 145006073969331142656 [-127401984,212336640,212336640,-127401984,-169869312,-169869312,-169869312,-169869312,-169869312], .P, .E [3,-1,-1,3,-1,-1,-1,-1,-1] 0 [0,2,1,4,3,5,6,7,8,9], .F 12230590464 11856015816, .D [-1,-1,-1,-1,3,3,-1,-1,-1] 12230590464 149382147840065667072 145006073969331142656 [-84934656,-84934656,-84934656,-84934656,339738624,339738624,-113246208,-113246208,-113246208], .P, .E [-1,-1,-1,-1,3,-1,3,-1,-1] 0 [0,1,2,3,4,5,7,6,8,9], .E [-1,-1,-1,-1,-1,3,3,-1,-1] 0 [0,1,2,3,4,6,7,5,8,9], .E [-1,-1,-1,-1,3,-1,-1,3,-1] 0 [0,1,2,3,4,5,8,6,7,9], .E [-1,-1,-1,-1,-1,3,-1,3,-1] 0 [0,1,2,3,4,6,8,5,7,9], .E [-1,-1,-1,-1,-1,-1,3,3,-1] 0 [0,1,2,3,4,7,8,5,6,9], .E [-1,-1,-1,-1,3,-1,-1,-1,3] 0 [0,1,2,3,4,5,9,6,7,8], .E [-1,-1,-1,-1,-1,3,-1,-1,3] 0 [0,1,2,3,4,6,9,5,7,8], .E [-1,-1,-1,-1,-1,-1,3,-1,3] 0 [0,1,2,3,4,7,9,5,6,8], .E [-1,-1,-1,-1,-1,-1,-1,3,3] 0 [0,1,2,3,4,8,9,5,6,7], .P, .E [-1,-1,-1,3,-1,-1,-1,-1] 0 [0,1,2,4,3,5,6,7,8], .E [-1,-1,-1,-1,3,-1,-1,-1] 0 [0,1,2,5,3,4,6,7,8], .E [-1,-1,-1,-1,-1,3,-1,-1] 0 [0,1,2,6,3,4,5,7,8], .E [-1,-1,-1,-1,-1,-1,3,-1] 0 [0,1,2,7,3,4,5,6,8], .E [-1,-1,-1,-1,-1,-1,-1,3] 0 [0,1,2,8,3,4,5,6,7], .D [3,3,-1,-1,-1,-1,-1,-1] 1337720832 1752976676930715648 1672738524182347776 [23887872,23887872,-15925248,-15925248,-15925248,-15925248,-15925248,-15925248], .D [3,3,3,-1,-1,-1,-1,-1,-1] 12230590464 147250040862180114432 142740354063560343552 [191102976,191102976,191102976,-127401984,-127401984,-127401984,-127401984,-127401984,-127401984], .P, .D [-1,-1,-1,3,3,-1,-1,-1,-1] 12060721152 145280647311554248704 142740354063560343552 [-63700992,-63700992,-63700992,339738624,339738624,-106168320,-106168320,-106168320,-106168320], .P, .E [-1,-1,-1,3,-1,3,-1,-1,-1] 0 [0,1,2,3,4,6,5,7,8,9], .E [-1,-1,-1,-1,3,3,-1,-1,-1] 0 [0,1,2,3,5,6,4,7,8,9], .E [-1,-1,-1,3,-1,-1,3,-1,-1] 0 [0,1,2,3,4,7,5,6,8,9], .E [-1,-1,-1,-1,3,-1,3,-1,-1] 0 [0,1,2,3,5,7,4,6,8,9], .E [-1,-1,-1,-1,-1,3,3,-1,-1] 0 [0,1,2,3,6,7,4,5,8,9], .E [-1,-1,-1,3,-1,-1,-1,3,-1] 0 [0,1,2,3,4,8,5,6,7,9], .E [-1,-1,-1,-1,3,-1,-1,3,-1] 0 [0,1,2,3,5,8,4,6,7,9], .E [-1,-1,-1,-1,-1,3,-1,3,-1] 0 [0,1,2,3,6,8,4,5,7,9], .E [-1,-1,-1,-1,-1,-1,3,3,-1] 0 [0,1,2,3,7,8,4,5,6,9], .E [-1,-1,-1,3,-1,-1,-1,-1,3] 0 [0,1,2,3,4,9,5,6,7,8], .E [-1,-1,-1,-1,3,-1,-1,-1,3] 0 [0,1,2,3,5,9,4,6,7,8], .E [-1,-1,-1,-1,-1,3,-1,-1,3] 0 [0,1,2,3,6,9,4,5,7,8], .E [-1,-1,-1,-1,-1,-1,3,-1,3] 0 [0,1,2,3,7,9,4,5,6,8]]
def c11_1 : List Instr := [.E [-1,-1,-1,-1,-1,-1,-1,3,3] 0 [0,1,2,3,8,9,4,5,6,7], .P, .F 1295253504 1306559389, .P, .E [-1,3,-1,-1,-1,-1,-1] 0 [0,2,1,3,4,5,6,7], .E [-1,-1,3,-1,-1,-1,-1] 0 [0,3,1,2,4,5,6,7], .E [-1,-1,-1,3,-1,-1,-1] 0 [0,4,1,2,3,5,6,7], .E [-1,-1,-1,-1,3,-1,-1] 0 [0,5,1,2,3,4,6,7], .E [-1,-1,-1,-1,-1,3,-1] 0 [0,6,1,2,3,4,5,7], .E [-1,-1,-1,-1,-1,-1,3] 0 [0,7,1,2,3,4,5,6], .F 135364608 143165486, .P, .F 14598144 11674026, .D [3,-1,-1,-1,-1,-1] 14598144 211344603217920 174715181895058 [331776,-165888,-165888,-165888,-165888,-165888], .E [-1,3,-1,-1,-1,-1,-1] 0 [0,1,3,4,5,6,7], .D [-1,-1,3,-1,-1,-1,-1] 141557760 19838213422055424 16901936146022400 [-1327104,-1327104,3096576,-1769472,-1769472,-1769472,-1769472], .E [-1,-1,-1,3,-1,-1,-1,-1] 0 [0,1,2,5,6,7,8], .E [-1,3,-1,3,-1,-1,-1,-1] 0 [0,1,3,5,6,7,8], .E [-1,-1,3,3,-1,-1,-1,-1] 0 [0,1,2,5,6,7,8], .D [-1,-1,-1,-1,3,-1,-1,-1] 1358954496 1823957849085050880 1593084308745093120 [-14155776,-14155776,-14155776,-14155776,28311552,-18874368,-18874368,-18874368], .E [-1,-1,-1,-1,-1,3,-1,-1,-1] 0 [0,1,2,3,7,8,9], .E [-1,3,-1,-1,-1,3,-1,-1,-1] 0 [0,1,3,5,7,8,9], .E [-1,-1,3,-1,-1,3,-1,-1,-1] 0 [0,1,2,4,7,8,9], .E [-1,-1,-1,3,-1,3,-1,-1,-1] 0 [0,1,2,3,7,8,9], .E [-1,-1,-1,-1,3,3,-1,-1,-1] 0 [0,1,2,3,7,8,9], .D [-1,-1,-1,-1,-1,-1,3,-1,-1] 12884901888 163426623278020558848 145006073969331142656 [-150994944,-150994944,-150994944,-150994944,-150994944,-150994944,251658240,-201326592,-201326592], .P, .E [-1,-1,-1,-1,-1,-1,-1,3,-1] 0 [0,1,2,3,4,5,6,8,7,9], .E [-1,-1,-1,-1,-1,-1,-1,-1,3] 0 [0,1,2,3,4,5,6,9,7,8], .F 12683575296 11432586679, .D [-1,-1,3,3,-1,-1,-1,-1,-1] 12683575296 160052301257213214720 145006073969331142656 [-113246208,-113246208,226492416,226492416,-113246208,-113246208,-150994944,-150994944,-150994944], .P, .E [-1,3,-1,-1,3,-1,-1,-1,-1] 0 [0,1,3,2,5,4,6,7,8,9], .E [3,-1,-1,-1,-1,3,-1,-1,-1] 0 [0,2,3,1,6,4,5,7,8,9], .F 12280922112 11807425587, .D [-1,-1,-1,-1,-1,-1,3,3,-1] 12280922112 148834960485340151808 145006073969331142656 [-75497472,-75497472,-75497472,-75497472,-75497472,-75497472,352321536,352321536,-100663296], .P, .E [-1,-1,-1,-1,-1,-1,3,-1,3] 0 [0,1,2,3,4,5,6,7,9,8], .E [-1,-1,-1,-1,-1,-1,-1,3,3] 0 [0,1,2,3,4,5,6,8,9,7], .F 11827937280 12259624865, .P, .E [-1,-1,-1,-1,-1,3,-1,-1] 0 [0,1,2,3,4,6,5,7,8], .E [-1,-1,-1,-1,-1,-1,3,-1] 0 [0,1,2,3,4,7,5,6,8], .E [-1,-1,-1,-1,-1,-1,-1,3] 0 [0,1,2,3,4,8,5,6,7], .F 1330642944 1207606863, .D [-1,3,3,-1,-1,-1,-1,-1] 1330642944 1763396748627148800 1613467205624659968 [-10616832,24772608,24772608,-10616832,-14155776,-14155776,-14155776,-14155776], .E [-1,-1,3,3,-1,-1,-1,-1,-1] 4 [0,1,2,6,7,8,9], .D [-1,3,-1,-1,3,-1,-1,-1,-1] 12457082880 151895789750836002816 141985114094970077184 [-84934656,226492416,-84934656,-84934656,226492416,-141557760,-141557760,-141557760,-141557760], .P, .F 12230590464 11609015486, .D [3,-1,3,3,-1,-1,-1,-1,-1] 12230590464 147073701187317399552 141985114094970077184 [198180864,-84934656,198180864,198180864,-84934656,-113246208,-113246208,-113246208,-113246208], .P, .D [-1,-1,-1,-1,-1,3,3,-1,-1] 12041846784 144863577262371373056 141985114094970077184 [-56623104,-70778880,-56623104,-56623104,-70778880,349175808,349175808,-94371840,-94371840], .P, .E [-1,-1,-1,-1,-1,3,-1,3,-1] 0 [0,1,2,3,4,5,6,8,7,9], .E [-1,-1,-1,-1,-1,-1,3,3,-1] 0 [0,1,2,3,4,5,7,8,6,9], .E [-1,-1,-1,-1,-1,3,-1,-1,3] 0 [0,1,2,3,4,5,6,9,7,8], .E [-1,-1,-1,-1,-1,-1,3,-1,3] 0 [0,1,2,3,4,5,7,9,6,8], .E [-1,-1,-1,-1,-1,-1,-1,3,3] 0 [0,1,2,3,4,5,8,9,6,7], .P, .E [3,-1,-1,3,-1,-1,-1,-1] 0 [0,2,1,4,3,5,6,7,8], .F 1283457024 1298033739, .P, .E [-1,-1,-1,3,-1,-1,-1] 0 [0,1,2,4,3,5,6,7], .E [-1,-1,-1,-1,3,-1,-1] 0 [0,1,2,5,3,4,6,7], .E [-1,-1,-1,-1,-1,3,-1] 0 [0,1,2,6,3,4,5,7], .E [-1,-1,-1,-1,-1,-1,3] 0 [0,1,2,7,3,4,5,6], .F 138018816 126258120, .D [3,3,-1,-1,-1,-1,-1] 138018816 18598325083176960 18281134135537828 [2654208,2654208,-1327104,-1327104,-1327104,-1327104,-1327104], .D [3,3,3,-1,-1,-1,-1,-1] 1274019840 1594270969554272256 1594270969554272257 [21233664,21233664,21233664,-10616832,-10616832,-10616832,-10616832,-10616832], .P, .F 1252786176 1295101987, .P, .F 132710400 142023214, .P, .E [-1,3,-1,-1,-1,-1] 0 [0,2,1,3,4,5,6], .E [-1,-1,3,-1,-1,-1] 0 [0,3,1,2,4,5,6], .E [-1,-1,-1,3,-1,-1] 0 [0,4,1,2,3,5,6], .E [-1,-1,-1,-1,3,-1] 0 [0,5,1,2,3,4,6], .E [-1,-1,-1,-1,-1,3] 0 [0,6,1,2,3,4,5], .F 13602816 15484455, .P, .F 1437696 1119338, .D [3,-1,-1,-1,-1] 1437696 2054739197952 1647926487207 [34560,-13824,-13824,-13824,-13824], .E [-1,3,-1,-1,-1,-1] 0 [0,1,3,4,5,6], .D [-1,-1,3,-1,-1,-1] 14155776 198994424758272 164107283166302 [-110592,-110592,331776,-147456,-147456,-147456], .E [-1,-1,-1,3,-1,-1,-1] 0 [0,1,2,5,6,7], .E [-1,3,-1,3,-1,-1,-1] 0 [0,1,3,5,6,7], .E [-1,-1,3,3,-1,-1,-1] 0 [0,1,2,5,6,7], .D [-1,-1,-1,-1,3,-1,-1] 138412032 18999560927969280 16063600113179689 [-1179648,-1179648,-1179648,-1179648,3145728,-1572864,-1572864], .E [-1,-1,-1,-1,-1,3,-1,-1] 0 [0,1,2,3,7,8], .E [-1,3,-1,-1,-1,3,-1,-1] 0 [0,1,3,5,7,8], .E [-1,-1,3,-1,-1,3,-1,-1] 0 [0,1,2,4,7,8], .E [-1,-1,-1,3,-1,3,-1,-1] 0 [0,1,2,3,7,8], .E [-1,-1,-1,-1,3,3,-1,-1] 0 [0,1,2,3,7,8], .D [-1,-1,-1,-1,-1,-1,3,-1] 1342177280 1783425452438716416 1538451787869061120 [-12582912,-12582912,-12582912,-12582912,-12582912,-12582912,29360128,-16777216], .E [-1,-1,-1,-1,-1,-1,-1,3,-1] 0 [0,1,2,3,4,9], .E [-1,3,-1,-1,-1,-1,-1,3,-1] 0 [0,1,3,4,7,9], .E [-1,-1,3,-1,-1,-1,-1,3,-1] 0 [0,1,2,4,6,9], .E [-1,-1,-1,3,-1,-1,-1,3,-1] 0 [0,1,2,3,5,9]]
def c11_2 : List Instr := [.E [-1,-1,-1,-1,3,-1,-1,3,-1] 0 [0,1,2,3,4,9], .E [-1,-1,-1,-1,-1,3,-1,3,-1] 0 [0,1,2,3,4,9], .E [-1,-1,-1,-1,-1,-1,3,3,-1] 0 [0,1,2,3,4,9], .D [-1,-1,-1,-1,-1,-1,-1,-1,3] 12884901888 161409010644958576640 143215875525265326080 [-134217728,-134217728,-134217728,-134217728,-134217728,-134217728,-134217728,-134217728,268435456], .P, .F 12616466432 11351504504, .D [-1,-1,-1,3,3,-1,-1,-1,-1] 12616466432 158526706883441459200 143215875525265326080 [-100663296,-100663296,-100663296,234881024,234881024,-100663296,-100663296,-100663296,-134217728], .P, .E [-1,-1,3,-1,-1,3,-1,-1,-1] 0 [0,1,2,4,3,6,5,7,8,9], .E [-1,3,-1,-1,-1,-1,3,-1,-1] 0 [0,1,3,4,2,7,5,6,8,9], .E [3,-1,-1,-1,-1,-1,-1,3,-1] 0 [0,2,3,4,1,8,5,6,7,9], .F 11744051200 12194759125, .P, .E [-1,-1,-1,-1,-1,-1,-1,3] 0 [0,1,2,3,4,5,6,8,7], .F 1308622848 1193713131, .D [-1,-1,3,3,-1,-1,-1,-1] 1308622848 1706793890029240320 1567337005110684309 [-9437184,-9437184,25165824,25165824,-9437184,-9437184,-12582912,-12582912], .E [-1,-1,-1,3,3,-1,-1,-1,-1] 3 [0,1,2,3,8,9], .D [-1,-1,3,-1,-1,3,-1,-1,-1] 12331253760 151489832465675059200 139635478637133692928 [-75497472,-94371840,232783872,-75497472,-75497472,232783872,-94371840,-125829120,-125829120], .P, .E [-1,3,-1,-1,-1,-1,3,-1,-1] 0 [0,1,3,2,4,5,7,6,8,9], .F 12079595520 11559615420, .D [3,-1,-1,3,3,-1,-1,-1,-1] 12079595520 143322554541438664704 139635478637133692928 [201326592,-75497472,-75497472,201326592,201326592,-75497472,-75497472,-100663296,-100663296], .P, .D [-1,-1,-1,-1,-1,-1,-1,3,3] 11878268928 139635478637133692928 139635478637133692928 [-50331648,-62914560,-62914560,-50331648,-50331648,-62914560,-62914560,352321536,352321536], .P, .P, .E [-1,3,-1,-1,3,-1,-1,-1] 0 [0,1,3,2,5,4,6,7,8], .E [3,-1,-1,-1,-1,3,-1,-1] 0 [0,2,3,1,6,4,5,7,8], .F 1258291200 1291120123, .P, .E [-1,-1,-1,-1,-1,3,-1] 0 [0,1,2,3,4,6,5,7], .E [-1,-1,-1,-1,-1,-1,3] 0 [0,1,2,3,4,7,5,6], .F 134479872 124454460, .D [-1,3,3,-1,-1,-1,-1] 134479872 18034739474595840 16829730164264578 [-884736,2654208,2654208,-884736,-1179648,-1179648,-1179648], .E [-1,-1,3,3,-1,-1,-1,-1] 8 [0,1,2,6,7,8], .D [-1,3,-1,-1,3,-1,-1,-1] 1274019840 1583850897857839104 1552235993136244579 [-7077888,24772608,-7077888,-7077888,24772608,-11796480,-11796480,-11796480], .D [-1,3,-1,3,3,-1,-1,-1,-1] 11777605632 138506799164896051200 135943194346247946240 [-56623104,198180864,-56623104,198180864,198180864,-56623104,-94371840,-94371840,-94371840], .P, .E [3,-1,3,-1,-1,3,-1,-1,-1] 0 [0,2,1,4,3,6,5,7,8,9], .F 11576279040 11743254796, .P, .F 1245708288 1243549696, .D [3,-1,3,3,-1,-1,-1,-1] 1245708288 1522933555632537600 1522933555632537601 [21233664,-7077888,21233664,21233664,-7077888,-9437184,-9437184,-9437184], .P, .P, .E [3,-1,-1,3,-1,-1,-1] 0 [0,2,1,4,3,5,6,7], .F 128974848 141080585, .P, .E [-1,-1,-1,3,-1,-1] 0 [0,1,2,4,3,5,6], .E [-1,-1,-1,-1,3,-1] 0 [0,1,2,5,3,4,6], .E [-1,-1,-1,-1,-1,3] 0 [0,1,2,6,3,4,5], .F 13713408 12890447, .D [3,3,-1,-1,-1,-1] 13713408 183165322788864 183165322788865 [276480,276480,-110592,-110592,-110592,-110592], .P, .F 13123584 15368792, .P, .E [-1,3,-1,-1,-1] 0 [0,2,1,3,4,5], .E [-1,-1,3,-1,-1] 0 [0,3,1,2,4,5], .E [-1,-1,-1,3,-1] 0 [0,4,1,2,3,5], .E [-1,-1,-1,-1,3] 0 [0,5,1,2,3,4], .F 1327104 1670213, .P, .F 138240 106705, .D [3,-1,-1,-1] 138240 19025362944 15082992095 [3456,-1152,-1152,-1152], .E [-1,-5,-1,-1,-1] 0 [0,1,3,4,5], .E [-1,3,-1,-1,-1] 0 [0,1,3,4,5], .D [-1,-1,3,-1,-1] 1376256 1884416901120 1532635368851 [-9216,-9216,33792,-12288,-12288], .E [-1,-1,-1,3,-1,-1] 0 [0,1,2,5,6], .E [-1,3,-1,3,-1,-1] 0 [0,1,3,5,6], .E [-1,-1,3,3,-1,-1] 0 [0,1,2,5,6], .D [-1,-1,-1,-1,3,-1] 13631488 184717953466368 153844031717376 [-98304,-98304,-98304,-98304,327680,-131072], .E [-1,-1,-1,-1,-1,3,-1] 0 [0,1,2,3,7], .E [-1,3,-1,-1,-1,3,-1] 0 [0,1,3,5,7], .E [-1,-1,3,-1,-1,3,-1] 0 [0,1,2,4,7], .E [-1,-1,-1,3,-1,3,-1] 0 [0,1,2,3,7], .E [-1,-1,-1,-1,3,3,-1] 0 [0,1,2,3,7], .D [-1,-1,-1,-1,-1,-1,3] 134217728 17381079811883008 16116744995052366 [-1048576,-1048576,-1048576,-1048576,-1048576,-1048576,3145728], .E [-1,-1,-1,-1,-1,-1,-1,3] 0 [0,1,2,3,4], .D [-1,-1,-1,3,3,-1,-1,-1] 1275068416 1621295865853378560 1511723130544467331 [-8388608,-8388608,-8388608,25165824,25165824,-8388608,-8388608,-8388608], .E [-1,-1,-1,-1,3,3,-1,-1,-1] 0 [0,1,2,3,4], .D [-1,-1,-1,3,-1,-1,3,-1,-1] 12079595520 145466267964067020800 136055081749002059776 [-67108864,-83886080,-83886080,234881024,-67108864,-67108864,234881024,-83886080,-83886080], .P, .E [-1,-1,3,-1,-1,-1,-1,3,-1] 0 [0,1,2,4,3,5,6,8,7,9], .E [-1,3,-1,-1,-1,-1,-1,-1,3] 0 [0,1,3,4,2,5,6,9,7,8], .D [3,-1,-1,-1,3,3,-1,-1,-1] 11811160064 136909428672063078400 136055081749002059776 [201326592,-67108864,-67108864,-67108864,201326592,201326592,-67108864,-67108864,-67108864], .P, .P, .E [-1,-1,3,-1,-1,3,-1,-1] 0 [0,1,2,4,3,6,5,7,8], .E [-1,3,-1,-1,-1,-1,3,-1] 0 [0,1,3,4,2,7,5,6,8], .E [3,-1,-1,-1,-1,-1,-1,3] 0 [0,2,3,4,1,8,5,6,7], .P, .F 130023424 122955025, .D [-1,-1,3,3,-1,-1,-1] 130023424 16866508370083840 16062158260352088 [-786432,-786432,2621440,2621440,-786432,-786432,-1048576], .D [-1,-1,3,-1,-1,3,-1,-1] 1237319680 1527001748655308800 1461728997409097553 [-6291456,-7864320,24641536,-6291456,-6291456,24641536,-7864320,-10485760], .D [-1,-1,3,-1,-1,-1,-1,3,-1] 11744051200 134516891370022502400 132027135249853972480 [-62914560,-62914560,230686720,-62914560,-62914560,-62914560,-62914560,230686720,-104857600], .P, .F 11475615744 11505015347, .P, .E [-1,3,-1,-1,-1,-1,3,-1] 0 [0,1,3,2,4,5,7,6,8], .F 1207959552 1236288108]
def c11_3 : List Instr := [.P, .E [-1,3,-1,-1,3,-1,-1] 0 [0,1,3,2,5,4,6,7], .E [3,-1,-1,-1,-1,3,-1] 0 [0,2,3,1,6,4,5,7], .P, .E [-1,-1,-1,-1,-1,3] 0 [0,1,2,3,4,6,5], .F 13172736 12713767, .D [-1,3,3,-1,-1,-1] 13172736 173173081374720 168486454297363 [-73728,270336,270336,-73728,-98304,-98304], .D [-1,3,-1,-1,3,-1,-1] 125829120 15414878143512576 15414878143512577 [-589824,2555904,-589824,-589824,2555904,-983040,-983040], .P, .F 122683392 132084519, .P, .E [3,-1,-1,3,-1,-1] 0 [0,2,1,4,3,5,6], .P, .E [-1,-1,-1,3,-1] 0 [0,1,2,4,3,5], .E [-1,-1,-1,-1,3] 0 [0,1,2,5,3,4], .F 1327104 1308655, .D [3,3,-1,-1,-1] 1327104 1712282664960 1712282664961 [27648,27648,-9216,-9216,-9216], .P, .P, .E [-1,3,-1,-1] 0 [0,2,1,3,4], .E [-1,-1,3,-1] 0 [0,3,1,2,4], .E [-1,-1,-1,3] 0 [0,4,1,2,3], .F 126720 179851, .P, .F 13056 10134, .D [3,-1,-1] 13056 169869312 135078918 [336,-96,-96], .E [-1,-5,-1,-1] 0 [0,1,3,4], .E [-1,3,-1,-1] 0 [0,1,3,4], .D [-1,-1,3,-1] 131072 17112760320 13931292824 [-768,-768,3328,-1024], .E [-1,-1,-1,-5,-1] 0 [0,1,2,5], .E [-1,-1,-1,3,-1] 0 [0,1,2,5], .E [-1,3,-1,3,-1] 0 [0,1,3,5], .E [-1,-1,3,3,-1] 0 [0,1,2,5], .D [-1,-1,-1,-1,3] 1310720 1649267441664 1646668863210 [-8192,-8192,-8192,-8192,32768], .E [-1,-1,-1,-1,-1,3] 0 [0,1,2,3], .D [-1,-1,3,3,-1,-1] 12582912 158054796492800 158054796492801 [-65536,-65536,262144,262144,-65536,-65536], .P, .E [-1,3,-1,-1,3,-1] 0 [0,1,3,2,5,4,6], .E [3,-1,-1,-1,-1,3] 0 [0,2,3,1,6,4,5], .P, .F 1261568 1291748, .P, .E [-1,-1,-1,3] 0 [0,1,2,4,3], .F 125952 132377, .P, .E [-1,3,-1] 0 [0,2,1,3], .E [-1,-1,3] 0 [0,3,1,2], .F 11904 19345, .P, .F 1216 960, .D [3,-1] 1216 1474560 1189952 [32,-8], .E [-1,-5,-1] 0 [0,1,3], .E [-1,3,-1] 0 [0,1,3], .D [-1,-1,3] 12288 145686528 145686529 [-64,-64,320], .P, .F 11776 13358, .P, .E [-1,3] 0 [0,2,1], .F 1104 2080, .P, .F 112 91, .D [3] 112 12144 12145 [3], .P, .F 96 364, .P, .P]
def c11 : List Instr := c11_0 ++ (c11_1 ++ (c11_2 ++ (c11_3)))
set_option maxRecDepth 100000 in
theorem run11 : run 11 106704142336 [-9, -5, -1, 3, 7] c11 [] [⟨[], 1, .leaf 11⟩] = true := by decide +kernel

def c15_0 : List Instr := [.D [] 15 224 96 [], .D [-1] 224 49920 22661 [-1], .D [-1,-1] 3328 11010048 5366713 [-16,-16], .D [-1,-1,-1] 49152 2399141888 1262600861 [-256,-256,-256], .D [-1,-1,-1,-1] 720896 515396075520 294708388394 [-4096,-4096,-4096,-4096], .D [-1,-1,-1,-1,-1] 10485760 108851651149824 68134905827034 [-65536,-65536,-65536,-65536,-65536], .D [-1,-1,-1,-1,-1,-1] 150994944 22517998136852480 15567707847889620 [-1048576,-1048576,-1048576,-1048576,-1048576,-1048576], .D [-1,-1,-1,-1,-1,-1,-1] 2147483648 4539628424389459968 3504218453146941685 [-16777216,-16777216,-16777216,-16777216,-16777216,-16777216,-16777216], .D [-1,-1,-1,-1,-1,-1,-1,-1] 30064771072 885443715538058477568 773501003434885596822 [-268435456,-268435456,-268435456,-268435456,-268435456,-268435456,-268435456,-268435456], .D [-1,-1,-1,-1,-1,-1,-1,-1,-1] 412316860416 167348862236693052260352 158168431628949819522035 [-4294967296,-4294967296,-4294967296,-4294967296,-4294967296,-4294967296,-4294967296,-4294967296,-4294967296], .D [3,-1,-1,-1,-1,-1,-1,-1,-1,-1] 5566277615616 30600934808995300984750080 30395680122049010731988288 [51539607552,-51539607552,-51539607552,-51539607552,-51539607552,-51539607552,-51539607552,-51539607552,-51539607552,-51539607552], .D [3,3,-1,-1,-1,-1,-1,-1,-1,-1,-1] 74217034874880 5453086582962962635482464256 5453086582962962635482464257 [618475290624,618475290624,-618475290624,-618475290624,-618475290624,-618475290624,-618475290624,-618475290624,-618475290624,-618475290624,-618475290624], .P, .D [-1,-1,3,-1,-1,-1,-1,-1,-1,-1,-1] 74217034874880 5453086582962962635482464256 5453086582962962635482464257 [-618475290624,-618475290624,618475290624,-773094113280,-773094113280,-773094113280,-773094113280,-773094113280,-773094113280,-773094113280,-773094113280], .P, .E [-1,-1,-1,3,-1,-1,-1,-1,-1,-1,-1] 0 [0,1,2,4,3,5,6,7,8,9,10,11], .E [-1,-1,-1,-1,3,-1,-1,-1,-1,-1,-1] 0 [0,1,2,5,3,4,6,7,8,9,10,11], .E [-1,-1,-1,-1,-1,3,-1,-1,-1,-1,-1] 0 [0,1,2,6,3,4,5,7,8,9,10,11], .E [-1,-1,-1,-1,-1,-1,3,-1,-1,-1,-1] 0 [0,1,2,7,3,4,5,6,8,9,10,11], .E [-1,-1,-1,-1,-1,-1,-1,3,-1,-1,-1] 0 [0,1,2,8,3,4,5,6,7,9,10,11], .E [-1,-1,-1,-1,-1,-1,-1,-1,3,-1,-1] 0 [0,1,2,9,3,4,5,6,7,8,10,11], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1] 0 [0,1,2,10,3,4,5,6,7,8,9,11], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3] 0 [0,1,2,11,3,4,5,6,7,8,9,10], .F 73804718014464 74961659694774, .P, .E [-1,3,-1,-1,-1,-1,-1,-1,-1,-1] 0 [0,2,1,3,4,5,6,7,8,9,10], .E [-1,-1,3,-1,-1,-1,-1,-1,-1,-1] 0 [0,3,1,2,4,5,6,7,8,9,10], .E [-1,-1,-1,3,-1,-1,-1,-1,-1,-1] 0 [0,4,1,2,3,5,6,7,8,9,10], .E [-1,-1,-1,-1,3,-1,-1,-1,-1,-1] 0 [0,5,1,2,3,4,6,7,8,9,10], .E [-1,-1,-1,-1,-1,3,-1,-1,-1,-1] 0 [0,6,1,2,3,4,5,7,8,9,10], .E [-1,-1,-1,-1,-1,-1,3,-1,-1,-1] 0 [0,7,1,2,3,4,5,6,8,9,10], .E [-1,-1,-1,-1,-1,-1,-1,3,-1,-1] 0 [0,8,1,2,3,4,5,6,7,9,10], .E [-1,-1,-1,-1,-1,-1,-1,-1,3,-1] 0 [0,9,1,2,3,4,5,6,7,8,10], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,3] 0 [0,10,1,2,3,4,5,6,7,8,9], .F 5497558138880 5528942005558, .P, .D [3,-1,-1,-1,-1,-1,-1,-1,-1] 412316860416 168511007113336754012160 153850094625419624951279 [4294967296,-3221225472,-3221225472,-3221225472,-3221225472,-3221225472,-3221225472,-3221225472,-3221225472], .E [-1,3,-1,-1,-1,-1,-1,-1,-1,-1] 0 [0,1,3,4,5,6,7,8,9,10], .D [-1,-1,3,-1,-1,-1,-1,-1,-1,-1] 5604932321280 31079074415385852562636800 29622946067361973620042789 [-38654705664,-38654705664,54760833024,-48318382080,-48318382080,-48318382080,-48318382080,-48318382080,-48318382080,-48318382080], .E [-1,-1,-1,3,-1,-1,-1,-1,-1,-1,-1] 0 [0,1,2,5,6,7,8,9,10,11], .E [-1,3,-1,3,-1,-1,-1,-1,-1,-1,-1] 0 [0,1,3,5,6,7,8,9,10,11], .E [-1,-1,3,3,-1,-1,-1,-1,-1,-1,-1] 0 [0,1,2,5,6,7,8,9,10,11], .D [-1,-1,-1,-1,3,-1,-1,-1,-1,-1,-1] 75376676044800 5615749677057028282279526400 5543277015332753200637623309 [-579820584960,-579820584960,-579820584960,-579820584960,676457349120,-724775731200,-724775731200,-724775731200,-724775731200,-724775731200,-724775731200], .D [-1,-1,3,3,-1,-1,-1,-1,-1,-1,-1,-1] 1001929970810880 996892390947916606799137996800 996892390947916606799137996801 [-6957847019520,-6957847019520,8117488189440,8117488189440,-6957847019520,-6957847019520,-8697308774400,-8697308774400,-8697308774400,-8697308774400,-8697308774400,-8697308774400], .P, .E [-1,3,-1,-1,3,-1,-1,-1,-1,-1,-1,-1] 0 [0,1,3,2,5,4,6,7,8,9,10,11,12], .E [3,-1,-1,-1,-1,3,-1,-1,-1,-1,-1,-1] 0 [0,2,3,1,6,4,5,7,8,9,10,11,12], .D [-1,-1,-1,-1,-1,-1,3,-1,-1,-1,-1,-1] 1000190509056000 991228229635712535169597440000 991228229635712535169597440001 [-8697308774400,-8697308774400,-8697308774400,-8697308774400,-8697308774400,-8697308774400,7972533043200,-10871635968000,-10871635968000,-10871635968000,-10871635968000,-10871635968000], .P, .E [-1,-1,-1,-1,-1,-1,-1,3,-1,-1,-1,-1] 0 [0,1,2,3,4,5,6,8,7,9,10,11,12], .E [-1,-1,-1,-1,-1,-1,-1,-1,3,-1,-1,-1] 0 [0,1,2,3,4,5,6,9,7,8,10,11,12], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,-1] 0 [0,1,2,3,4,5,6,10,7,8,9,11,12], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1] 0 [0,1,2,3,4,5,6,11,7,8,9,10,12], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3] 0 [0,1,2,3,4,5,6,12,7,8,9,10,11], .F 997291406131200 998221206192731, .P, .E [-1,-1,-1,-1,-1,3,-1,-1,-1,-1,-1] 0 [0,1,2,3,4,6,5,7,8,9,10,11], .E [-1,-1,-1,-1,-1,-1,3,-1,-1,-1,-1] 0 [0,1,2,3,4,7,5,6,8,9,10,11], .E [-1,-1,-1,-1,-1,-1,-1,3,-1,-1,-1] 0 [0,1,2,3,4,8,5,6,7,9,10,11], .E [-1,-1,-1,-1,-1,-1,-1,-1,3,-1,-1] 0 [0,1,2,3,4,9,5,6,7,8,10,11], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1] 0 [0,1,2,3,4,10,5,6,7,8,9,11], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3] 0 [0,1,2,3,4,11,5,6,7,8,9,10], .F 75144747810816 72512387703951, .D [-1,3,3,-1,-1,-1,-1,-1,-1,-1,-1] 75144747810816 5615749677057028282279526400 5509217022121383195172877108 [-463856467968,657129996288,657129996288,-463856467968,-579820584960,-579820584960,-579820584960,-579820584960,-579820584960,-579820584960,-579820584960], .D [-1,3,-1,-1,3,-1,-1,-1,-1,-1,-1,-1] 1001929970810880 993825029744999940316679110656 993825029744999940316679110657 [-5566277615616,8349416423424,-5566277615616,-5566277615616,8349416423424,-8349416423424,-8349416423424,-8349416423424,-8349416423424,-8349416423424,-8349416423424,-8349416423424], .P, .D [3,-1,3,3,-1,-1,-1,-1,-1,-1,-1,-1] 996363693195264 989642264468295395113326084096 989642264468295395113326084097 [7885559955456,-5566277615616,7885559955456,7885559955456,-5566277615616,-6957847019520,-6957847019520,-6957847019520,-6957847019520,-6957847019520,-6957847019520,-6957847019520], .P, .D [-1,-1,-1,-1,-1,3,3,-1,-1,-1,-1,-1] 996363693195264 989642264468295395113326084096 989642264468295395113326084097 [-4638564679680,-5566277615616,-4638564679680,-4638564679680,-5566277615616,11828339933184,11828339933184,-6957847019520,-6957847019520,-6957847019520,-6957847019520,-6957847019520], .P, .E [-1,-1,-1,-1,-1,3,-1,3,-1,-1,-1,-1] 0 [0,1,2,3,4,5,6,8,7,9,10,11,12], .E [-1,-1,-1,-1,-1,-1,3,3,-1,-1,-1,-1] 0 [0,1,2,3,4,5,7,8,6,9,10,11,12], .E [-1,-1,-1,-1,-1,3,-1,-1,3,-1,-1,-1] 0 [0,1,2,3,4,5,6,9,7,8,10,11,12], .E [-1,-1,-1,-1,-1,-1,3,-1,3,-1,-1,-1] 0 [0,1,2,3,4,5,7,9,6,8,10,11,12], .E [-1,-1,-1,-1,-1,-1,-1,3,3,-1,-1,-1] 0 [0,1,2,3,4,5,8,9,6,7,10,11,12], .E [-1,-1,-1,-1,-1,3,-1,-1,-1,3,-1,-1] 0 [0,1,2,3,4,5,6,10,7,8,9,11,12], .E [-1,-1,-1,-1,-1,-1,3,-1,-1,3,-1,-1] 0 [0,1,2,3,4,5,7,10,6,8,9,11,12], .E [-1,-1,-1,-1,-1,-1,-1,3,-1,3,-1,-1] 0 [0,1,2,3,4,5,8,10,6,7,9,11,12], .E [-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1,-1] 0 [0,1,2,3,4,5,9,10,6,7,8,11,12], .E [-1,-1,-1,-1,-1,3,-1,-1,-1,-1,3,-1] 0 [0,1,2,3,4,5,6,11,7,8,9,10,12], .E [-1,-1,-1,-1,-1,-1,3,-1,-1,-1,3,-1] 0 [0,1,2,3,4,5,7,11,6,8,9,10,12], .E [-1,-1,-1,-1,-1,-1,-1,3,-1,-1,3,-1] 0 [0,1,2,3,4,5,8,11,6,7,9,10,12], .E [-1,-1,-1,-1,-1,-1,-1,-1,3,-1,3,-1] 0 [0,1,2,3,4,5,9,11,6,7,8,10,12], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1] 0 [0,1,2,3,4,5,10,11,6,7,8,9,12], .E [-1,-1,-1,-1,-1,3,-1,-1,-1,-1,-1,3] 0 [0,1,2,3,4,5,6,12,7,8,9,10,11], .E [-1,-1,-1,-1,-1,-1,3,-1,-1,-1,-1,3] 0 [0,1,2,3,4,5,7,12,6,8,9,10,11], .E [-1,-1,-1,-1,-1,-1,-1,3,-1,-1,-1,3] 0 [0,1,2,3,4,5,8,12,6,7,9,10,11], .E [-1,-1,-1,-1,-1,-1,-1,-1,3,-1,-1,3] 0 [0,1,2,3,4,5,9,12,6,7,8,10,11], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,3] 0 [0,1,2,3,4,5,10,12,6,7,8,9,11], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] 0 [0,1,2,3,4,5,11,12,6,7,8,9,10], .P, .E [3,-1,-1,3,-1,-1,-1,-1,-1,-1,-1] 0 [0,2,1,4,3,5,6,7,8,9,10,11], .F 74603581931520 74101851723545, .D [-1,-1,-1,-1,3,3,-1,-1,-1,-1,-1] 74603581931520 5550752574313312677160550400 5550752574313312677160550401 [-386547056640,-386547056640,-386547056640,-386547056640,918049259520,918049259520,-483183820800,-483183820800,-483183820800,-483183820800,-483183820800], .P, .E [-1,-1,-1,-1,3,-1,3,-1,-1,-1,-1] 0 [0,1,2,3,4,5,7,6,8,9,10,11], .E [-1,-1,-1,-1,-1,3,3,-1,-1,-1,-1] 0 [0,1,2,3,4,6,7,5,8,9,10,11], .E [-1,-1,-1,-1,3,-1,-1,3,-1,-1,-1] 0 [0,1,2,3,4,5,8,6,7,9,10,11], .E [-1,-1,-1,-1,-1,3,-1,3,-1,-1,-1] 0 [0,1,2,3,4,6,8,5,7,9,10,11], .E [-1,-1,-1,-1,-1,-1,3,3,-1,-1,-1] 0 [0,1,2,3,4,7,8,5,6,9,10,11]]
def c15_1 : List Instr := [.E [-1,-1,-1,-1,3,-1,-1,-1,3,-1,-1] 0 [0,1,2,3,4,5,9,6,7,8,10,11], .E [-1,-1,-1,-1,-1,3,-1,-1,3,-1,-1] 0 [0,1,2,3,4,6,9,5,7,8,10,11], .E [-1,-1,-1,-1,-1,-1,3,-1,3,-1,-1] 0 [0,1,2,3,4,7,9,5,6,8,10,11], .E [-1,-1,-1,-1,-1,-1,-1,3,3,-1,-1] 0 [0,1,2,3,4,8,9,5,6,7,10,11], .E [-1,-1,-1,-1,3,-1,-1,-1,-1,3,-1] 0 [0,1,2,3,4,5,10,6,7,8,9,11], .E [-1,-1,-1,-1,-1,3,-1,-1,-1,3,-1] 0 [0,1,2,3,4,6,10,5,7,8,9,11], .E [-1,-1,-1,-1,-1,-1,3,-1,-1,3,-1] 0 [0,1,2,3,4,7,10,5,6,8,9,11], .E [-1,-1,-1,-1,-1,-1,-1,3,-1,3,-1] 0 [0,1,2,3,4,8,10,5,6,7,9,11], .E [-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1] 0 [0,1,2,3,4,9,10,5,6,7,8,11], .E [-1,-1,-1,-1,3,-1,-1,-1,-1,-1,3] 0 [0,1,2,3,4,5,11,6,7,8,9,10], .E [-1,-1,-1,-1,-1,3,-1,-1,-1,-1,3] 0 [0,1,2,3,4,6,11,5,7,8,9,10], .E [-1,-1,-1,-1,-1,-1,3,-1,-1,-1,3] 0 [0,1,2,3,4,7,11,5,6,8,9,10], .E [-1,-1,-1,-1,-1,-1,-1,3,-1,-1,3] 0 [0,1,2,3,4,8,11,5,6,7,9,10], .E [-1,-1,-1,-1,-1,-1,-1,-1,3,-1,3] 0 [0,1,2,3,4,9,11,5,6,7,8,10], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] 0 [0,1,2,3,4,10,11,5,6,7,8,9], .P, .E [-1,-1,-1,3,-1,-1,-1,-1,-1,-1] 0 [0,1,2,4,3,5,6,7,8,9,10], .E [-1,-1,-1,-1,3,-1,-1,-1,-1,-1] 0 [0,1,2,5,3,4,6,7,8,9,10], .E [-1,-1,-1,-1,-1,3,-1,-1,-1,-1] 0 [0,1,2,6,3,4,5,7,8,9,10], .E [-1,-1,-1,-1,-1,-1,3,-1,-1,-1] 0 [0,1,2,7,3,4,5,6,8,9,10], .E [-1,-1,-1,-1,-1,-1,-1,3,-1,-1] 0 [0,1,2,8,3,4,5,6,7,9,10], .E [-1,-1,-1,-1,-1,-1,-1,-1,3,-1] 0 [0,1,2,9,3,4,5,6,7,8,10], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,3] 0 [0,1,2,10,3,4,5,6,7,8,9], .F 5566277615616 5260922534556, .D [3,3,-1,-1,-1,-1,-1,-1,-1,-1] 5566277615616 30600934808995300984750080 30395680122049010731988288 [51539607552,51539607552,-38654705664,-38654705664,-38654705664,-38654705664,-38654705664,-38654705664,-38654705664,-38654705664], .D [3,3,3,-1,-1,-1,-1,-1,-1,-1,-1] 74217034874880 5494397844955106291811876864 5494397844955106291811876865 [618475290624,618475290624,618475290624,-463856467968,-463856467968,-463856467968,-463856467968,-463856467968,-463856467968,-463856467968,-463856467968], .P, .D [-1,-1,-1,3,3,-1,-1,-1,-1,-1,-1] 74217034874880 5494397844955106291811876864 5494397844955106291811876865 [-309237645312,-309237645312,-309237645312,927712935936,927712935936,-463856467968,-463856467968,-463856467968,-463856467968,-463856467968,-463856467968], .P, .E [-1,-1,-1,3,-1,3,-1,-1,-1,-1,-1] 0 [0,1,2,3,4,6,5,7,8,9,10,11], .E [-1,-1,-1,-1,3,3,-1,-1,-1,-1,-1] 0 [0,1,2,3,5,6,4,7,8,9,10,11], .E [-1,-1,-1,3,-1,-1,3,-1,-1,-1,-1] 0 [0,1,2,3,4,7,5,6,8,9,10,11], .E [-1,-1,-1,-1,3,-1,3,-1,-1,-1,-1] 0 [0,1,2,3,5,7,4,6,8,9,10,11], .E [-1,-1,-1,-1,-1,3,3,-1,-1,-1,-1] 0 [0,1,2,3,6,7,4,5,8,9,10,11], .E [-1,-1,-1,3,-1,-1,-1,3,-1,-1,-1] 0 [0,1,2,3,4,8,5,6,7,9,10,11], .E [-1,-1,-1,-1,3,-1,-1,3,-1,-1,-1] 0 [0,1,2,3,5,8,4,6,7,9,10,11], .E [-1,-1,-1,-1,-1,3,-1,3,-1,-1,-1] 0 [0,1,2,3,6,8,4,5,7,9,10,11], .E [-1,-1,-1,-1,-1,-1,3,3,-1,-1,-1] 0 [0,1,2,3,7,8,4,5,6,9,10,11], .E [-1,-1,-1,3,-1,-1,-1,-1,3,-1,-1] 0 [0,1,2,3,4,9,5,6,7,8,10,11], .E [-1,-1,-1,-1,3,-1,-1,-1,3,-1,-1] 0 [0,1,2,3,5,9,4,6,7,8,10,11], .E [-1,-1,-1,-1,-1,3,-1,-1,3,-1,-1] 0 [0,1,2,3,6,9,4,5,7,8,10,11], .E [-1,-1,-1,-1,-1,-1,3,-1,3,-1,-1] 0 [0,1,2,3,7,9,4,5,6,8,10,11], .E [-1,-1,-1,-1,-1,-1,-1,3,3,-1,-1] 0 [0,1,2,3,8,9,4,5,6,7,10,11], .E [-1,-1,-1,3,-1,-1,-1,-1,-1,3,-1] 0 [0,1,2,3,4,10,5,6,7,8,9,11], .E [-1,-1,-1,-1,3,-1,-1,-1,-1,3,-1] 0 [0,1,2,3,5,10,4,6,7,8,9,11], .E [-1,-1,-1,-1,-1,3,-1,-1,-1,3,-1] 0 [0,1,2,3,6,10,4,5,7,8,9,11], .E [-1,-1,-1,-1,-1,-1,3,-1,-1,3,-1] 0 [0,1,2,3,7,10,4,5,6,8,9,11], .E [-1,-1,-1,-1,-1,-1,-1,3,-1,3,-1] 0 [0,1,2,3,8,10,4,5,6,7,9,11], .E [-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1] 0 [0,1,2,3,9,10,4,5,6,7,8,11], .E [-1,-1,-1,3,-1,-1,-1,-1,-1,-1,3] 0 [0,1,2,3,4,11,5,6,7,8,9,10], .E [-1,-1,-1,-1,3,-1,-1,-1,-1,-1,3] 0 [0,1,2,3,5,11,4,6,7,8,9,10], .E [-1,-1,-1,-1,-1,3,-1,-1,-1,-1,3] 0 [0,1,2,3,6,11,4,5,7,8,9,10], .E [-1,-1,-1,-1,-1,-1,3,-1,-1,-1,3] 0 [0,1,2,3,7,11,4,5,6,8,9,10], .E [-1,-1,-1,-1,-1,-1,-1,3,-1,-1,3] 0 [0,1,2,3,8,11,4,5,6,7,9,10], .E [-1,-1,-1,-1,-1,-1,-1,-1,3,-1,3] 0 [0,1,2,3,9,11,4,5,6,7,8,10], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] 0 [0,1,2,3,10,11,4,5,6,7,8,9], .P, .F 5514738008064 5460366809996, .D [-1,-1,3,3,-1,-1,-1,-1,-1,-1] 5514738008064 30345927018920340143210496 30310617633809766421471997 [-25769803776,-25769803776,70866960384,70866960384,-32212254720,-32212254720,-32212254720,-32212254720,-32212254720,-32212254720], .D [-1,-1,-1,-1,-1,3,3,-1,-1,-1,-1] 73598559584256 5403731950258871255942823936 5403731950258871255942823937 [-257698037760,-360777252864,-360777252864,-386547056640,-386547056640,927712935936,927712935936,-450971566080,-450971566080,-450971566080,-450971566080], .P, .E [-1,-1,-1,-1,-1,3,-1,3,-1,-1,-1] 0 [0,1,2,3,4,5,6,8,7,9,10,11], .E [-1,-1,-1,-1,-1,-1,3,3,-1,-1,-1] 0 [0,1,2,3,4,5,7,8,6,9,10,11], .E [-1,-1,-1,-1,-1,3,-1,-1,3,-1,-1] 0 [0,1,2,3,4,5,6,9,7,8,10,11], .E [-1,-1,-1,-1,-1,-1,3,-1,3,-1,-1] 0 [0,1,2,3,4,5,7,9,6,8,10,11], .E [-1,-1,-1,-1,-1,-1,-1,3,3,-1,-1] 0 [0,1,2,3,4,5,8,9,6,7,10,11], .E [-1,-1,-1,-1,-1,3,-1,-1,-1,3,-1] 0 [0,1,2,3,4,5,6,10,7,8,9,11], .E [-1,-1,-1,-1,-1,-1,3,-1,-1,3,-1] 0 [0,1,2,3,4,5,7,10,6,8,9,11], .E [-1,-1,-1,-1,-1,-1,-1,3,-1,3,-1] 0 [0,1,2,3,4,5,8,10,6,7,9,11], .E [-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1] 0 [0,1,2,3,4,5,9,10,6,7,8,11], .E [-1,-1,-1,-1,-1,3,-1,-1,-1,-1,3] 0 [0,1,2,3,4,5,6,11,7,8,9,10], .E [-1,-1,-1,-1,-1,-1,3,-1,-1,-1,3] 0 [0,1,2,3,4,5,7,11,6,8,9,10], .E [-1,-1,-1,-1,-1,-1,-1,3,-1,-1,3] 0 [0,1,2,3,4,5,8,11,6,7,9,10], .E [-1,-1,-1,-1,-1,-1,-1,-1,3,-1,3] 0 [0,1,2,3,4,5,9,11,6,7,8,10], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] 0 [0,1,2,3,4,5,10,11,6,7,8,9], .P, .E [-1,-1,3,-1,3,-1,-1,-1,-1,-1] 0 [0,1,2,3,5,4,6,7,8,9,10], .E [-1,-1,-1,3,3,-1,-1,-1,-1,-1] 0 [0,1,2,4,5,3,6,7,8,9,10], .E [-1,-1,3,-1,-1,3,-1,-1,-1,-1] 0 [0,1,2,3,6,4,5,7,8,9,10], .E [-1,-1,-1,3,-1,3,-1,-1,-1,-1] 0 [0,1,2,4,6,3,5,7,8,9,10], .E [-1,-1,-1,-1,3,3,-1,-1,-1,-1] 0 [0,1,2,5,6,3,4,7,8,9,10], .E [-1,-1,3,-1,-1,-1,3,-1,-1,-1] 0 [0,1,2,3,7,4,5,6,8,9,10], .E [-1,-1,-1,3,-1,-1,3,-1,-1,-1] 0 [0,1,2,4,7,3,5,6,8,9,10], .E [-1,-1,-1,-1,3,-1,3,-1,-1,-1] 0 [0,1,2,5,7,3,4,6,8,9,10], .E [-1,-1,-1,-1,-1,3,3,-1,-1,-1] 0 [0,1,2,6,7,3,4,5,8,9,10], .E [-1,-1,3,-1,-1,-1,-1,3,-1,-1] 0 [0,1,2,3,8,4,5,6,7,9,10], .E [-1,-1,-1,3,-1,-1,-1,3,-1,-1] 0 [0,1,2,4,8,3,5,6,7,9,10], .E [-1,-1,-1,-1,3,-1,-1,3,-1,-1] 0 [0,1,2,5,8,3,4,6,7,9,10], .E [-1,-1,-1,-1,-1,3,-1,3,-1,-1] 0 [0,1,2,6,8,3,4,5,7,9,10], .E [-1,-1,-1,-1,-1,-1,3,3,-1,-1] 0 [0,1,2,7,8,3,4,5,6,9,10], .E [-1,-1,3,-1,-1,-1,-1,-1,3,-1] 0 [0,1,2,3,9,4,5,6,7,8,10], .E [-1,-1,-1,3,-1,-1,-1,-1,3,-1] 0 [0,1,2,4,9,3,5,6,7,8,10], .E [-1,-1,-1,-1,3,-1,-1,-1,3,-1] 0 [0,1,2,5,9,3,4,6,7,8,10], .E [-1,-1,-1,-1,-1,3,-1,-1,3,-1] 0 [0,1,2,6,9,3,4,5,7,8,10], .E [-1,-1,-1,-1,-1,-1,3,-1,3,-1] 0 [0,1,2,7,9,3,4,5,6,8,10], .E [-1,-1,-1,-1,-1,-1,-1,3,3,-1] 0 [0,1,2,8,9,3,4,5,6,7,10], .E [-1,-1,3,-1,-1,-1,-1,-1,-1,3] 0 [0,1,2,3,10,4,5,6,7,8,9], .E [-1,-1,-1,3,-1,-1,-1,-1,-1,3] 0 [0,1,2,4,10,3,5,6,7,8,9], .E [-1,-1,-1,-1,3,-1,-1,-1,-1,3] 0 [0,1,2,5,10,3,4,6,7,8,9], .E [-1,-1,-1,-1,-1,3,-1,-1,-1,3] 0 [0,1,2,6,10,3,4,5,7,8,9]]
def c15_2 : List Instr := [.E [-1,-1,-1,-1,-1,-1,3,-1,-1,3] 0 [0,1,2,7,10,3,4,5,6,8,9], .E [-1,-1,-1,-1,-1,-1,-1,3,-1,3] 0 [0,1,2,8,10,3,4,5,6,7,9], .E [-1,-1,-1,-1,-1,-1,-1,-1,3,3] 0 [0,1,2,9,10,3,4,5,6,7,8], .P, .E [-1,3,-1,-1,-1,-1,-1,-1,-1] 0 [0,2,1,3,4,5,6,7,8,9], .E [-1,-1,3,-1,-1,-1,-1,-1,-1] 0 [0,3,1,2,4,5,6,7,8,9], .E [-1,-1,-1,3,-1,-1,-1,-1,-1] 0 [0,4,1,2,3,5,6,7,8,9], .E [-1,-1,-1,-1,3,-1,-1,-1,-1] 0 [0,5,1,2,3,4,6,7,8,9], .E [-1,-1,-1,-1,-1,3,-1,-1,-1] 0 [0,6,1,2,3,4,5,7,8,9], .E [-1,-1,-1,-1,-1,-1,3,-1,-1] 0 [0,7,1,2,3,4,5,6,8,9], .E [-1,-1,-1,-1,-1,-1,-1,3,-1] 0 [0,8,1,2,3,4,5,6,7,9], .E [-1,-1,-1,-1,-1,-1,-1,-1,3] 0 [0,9,1,2,3,4,5,6,7,8], .F 403726925824 400173119752, .D [3,3,-1,-1,-1,-1,-1,-1,-1] 403726925824 162700282730118245253120 162700282730118245253121 [5368709120,5368709120,-2147483648,-2147483648,-2147483648,-2147483648,-2147483648,-2147483648,-2147483648], .P, .E [3,-1,3,-1,-1,-1,-1,-1,-1] 0 [0,1,3,2,4,5,6,7,8,9], .E [-1,3,3,-1,-1,-1,-1,-1,-1] 0 [0,2,3,1,4,5,6,7,8,9], .E [3,-1,-1,3,-1,-1,-1,-1,-1] 0 [0,1,4,2,3,5,6,7,8,9], .E [-1,3,-1,3,-1,-1,-1,-1,-1] 0 [0,2,4,1,3,5,6,7,8,9], .E [-1,-1,3,3,-1,-1,-1,-1,-1] 0 [0,3,4,1,2,5,6,7,8,9], .E [3,-1,-1,-1,3,-1,-1,-1,-1] 0 [0,1,5,2,3,4,6,7,8,9], .E [-1,3,-1,-1,3,-1,-1,-1,-1] 0 [0,2,5,1,3,4,6,7,8,9], .E [-1,-1,3,-1,3,-1,-1,-1,-1] 0 [0,3,5,1,2,4,6,7,8,9], .E [-1,-1,-1,3,3,-1,-1,-1,-1] 0 [0,4,5,1,2,3,6,7,8,9], .E [3,-1,-1,-1,-1,3,-1,-1,-1] 0 [0,1,6,2,3,4,5,7,8,9], .E [-1,3,-1,-1,-1,3,-1,-1,-1] 0 [0,2,6,1,3,4,5,7,8,9], .E [-1,-1,3,-1,-1,3,-1,-1,-1] 0 [0,3,6,1,2,4,5,7,8,9], .E [-1,-1,-1,3,-1,3,-1,-1,-1] 0 [0,4,6,1,2,3,5,7,8,9], .E [-1,-1,-1,-1,3,3,-1,-1,-1] 0 [0,5,6,1,2,3,4,7,8,9], .E [3,-1,-1,-1,-1,-1,3,-1,-1] 0 [0,1,7,2,3,4,5,6,8,9], .E [-1,3,-1,-1,-1,-1,3,-1,-1] 0 [0,2,7,1,3,4,5,6,8,9], .E [-1,-1,3,-1,-1,-1,3,-1,-1] 0 [0,3,7,1,2,4,5,6,8,9], .E [-1,-1,-1,3,-1,-1,3,-1,-1] 0 [0,4,7,1,2,3,5,6,8,9], .E [-1,-1,-1,-1,3,-1,3,-1,-1] 0 [0,5,7,1,2,3,4,6,8,9], .E [-1,-1,-1,-1,-1,3,3,-1,-1] 0 [0,6,7,1,2,3,4,5,8,9], .E [3,-1,-1,-1,-1,-1,-1,3,-1] 0 [0,1,8,2,3,4,5,6,7,9], .E [-1,3,-1,-1,-1,-1,-1,3,-1] 0 [0,2,8,1,3,4,5,6,7,9], .E [-1,-1,3,-1,-1,-1,-1,3,-1] 0 [0,3,8,1,2,4,5,6,7,9], .E [-1,-1,-1,3,-1,-1,-1,3,-1] 0 [0,4,8,1,2,3,5,6,7,9], .E [-1,-1,-1,-1,3,-1,-1,3,-1] 0 [0,5,8,1,2,3,4,6,7,9], .E [-1,-1,-1,-1,-1,3,-1,3,-1] 0 [0,6,8,1,2,3,4,5,7,9], .E [-1,-1,-1,-1,-1,-1,3,3,-1] 0 [0,7,8,1,2,3,4,5,6,9], .E [3,-1,-1,-1,-1,-1,-1,-1,3] 0 [0,1,9,2,3,4,5,6,7,8], .E [-1,3,-1,-1,-1,-1,-1,-1,3] 0 [0,2,9,1,3,4,5,6,7,8], .E [-1,-1,3,-1,-1,-1,-1,-1,3] 0 [0,3,9,1,2,4,5,6,7,8], .E [-1,-1,-1,3,-1,-1,-1,-1,3] 0 [0,4,9,1,2,3,5,6,7,8], .E [-1,-1,-1,-1,3,-1,-1,-1,3] 0 [0,5,9,1,2,3,4,6,7,8], .E [-1,-1,-1,-1,-1,3,-1,-1,3] 0 [0,6,9,1,2,3,4,5,7,8], .E [-1,-1,-1,-1,-1,-1,3,-1,3] 0 [0,7,9,1,2,3,4,5,6,8], .E [-1,-1,-1,-1,-1,-1,-1,3,3] 0 [0,8,9,1,2,3,4,5,6,7], .P, .F 29796335616 24490577731, .D [3,-1,-1,-1,-1,-1,-1,-1] 29796335616 881984951024237936640 754196628089020847230 [335544320,-201326592,-201326592,-201326592,-201326592,-201326592,-201326592,-201326592], .E [-1,-5,-1,-1,-1,-1,-1,-1,-1] 0 [0,1,3,4,5,6,7,8,9], .E [-1,3,-1,-1,-1,-1,-1,-1,-1] 0 [0,1,3,4,5,6,7,8,9], .D [-1,-1,3,-1,-1,-1,-1,-1,-1] 410706247680 167366372232044268748800 148820820616114152950514 [-2415919104,-2415919104,4429185024,-3019898880,-3019898880,-3019898880,-3019898880,-3019898880,-3019898880], .E [-1,-1,-1,3,-1,-1,-1,-1,-1,-1] 0 [0,1,2,5,6,7,8,9,10], .E [-1,3,-1,3,-1,-1,-1,-1,-1,-1] 0 [0,1,3,5,6,7,8,9,10], .E [-1,-1,3,3,-1,-1,-1,-1,-1,-1] 0 [0,1,2,5,6,7,8,9,10], .D [-1,-1,-1,-1,3,-1,-1,-1,-1,-1] 5617011916800 31255341701921431879680000 28857951600295435717178806 [-36238786560,-36238786560,-36238786560,-36238786560,57378078720,-45298483200,-45298483200,-45298483200,-45298483200,-45298483200], .E [-1,-1,-1,-1,-1,3,-1,-1,-1,-1,-1] 0 [0,1,2,3,7,8,9,10,11], .E [-1,3,-1,-1,-1,3,-1,-1,-1,-1,-1] 0 [0,1,3,5,7,8,9,10,11], .E [-1,-1,3,-1,-1,3,-1,-1,-1,-1,-1] 0 [0,1,2,4,7,8,9,10,11], .E [-1,-1,-1,3,-1,3,-1,-1,-1,-1,-1] 0 [0,1,2,3,7,8,9,10,11], .E [-1,-1,-1,-1,3,3,-1,-1,-1,-1,-1] 0 [0,1,2,3,7,8,9,10,11], .D [-1,-1,-1,-1,-1,-1,3,-1,-1,-1,-1] 76101451776000 5724947698815703449600000000 5472123034713178939483283994 [-543581798400,-543581798400,-543581798400,-543581798400,-543581798400,-543581798400,724775731200,-679477248000,-679477248000,-679477248000,-679477248000], .E [-1,-1,-1,-1,-1,-1,-1,3,-1,-1,-1,-1] 0 [0,1,2,3,4,9,10,11,12], .E [-1,3,-1,-1,-1,-1,-1,3,-1,-1,-1,-1] 0 [0,1,3,4,7,9,10,11,12], .E [-1,-1,3,-1,-1,-1,-1,3,-1,-1,-1,-1] 0 [0,1,2,4,6,9,10,11,12], .E [-1,-1,-1,3,-1,-1,-1,3,-1,-1,-1,-1] 0 [0,1,2,3,5,9,10,11,12], .E [-1,-1,-1,-1,3,-1,-1,3,-1,-1,-1,-1] 0 [0,1,2,3,4,9,10,11,12], .E [-1,-1,-1,-1,-1,3,-1,3,-1,-1,-1,-1] 0 [0,1,2,3,4,9,10,11,12], .E [-1,-1,-1,-1,-1,-1,3,3,-1,-1,-1,-1] 0 [0,1,2,3,4,9,10,11,12], .D [-1,-1,-1,-1,-1,-1,-1,-1,3,-1,-1,-1] 1019215872000000 1027565322188464016326656000000 1003782461759997146380198956522 [-8153726976000,-8153726976000,-8153726976000,-8153726976000,-8153726976000,-8153726976000,-8153726976000,-8153726976000,8833204224000,-10192158720000,-10192158720000,-10192158720000], .D [-1,-1,-1,-1,3,3,-1,-1,-1,-1,-1,-1,-1] 13502571872256000 180940850211446924614041600000000 178099688215130922257743872000000 [-97844723712000,-97844723712000,-97844723712000,-97844723712000,105998450688000,105998450688000,-97844723712000,-97844723712000,-97844723712000,-97844723712000,-122305904640000,-122305904640000,-122305904640000], .P, .E [-1,-1,-1,3,-1,-1,3,-1,-1,-1,-1,-1,-1] 0 [0,1,2,3,5,4,7,6,8,9,10,11,12,13], .E [-1,-1,3,-1,-1,-1,-1,3,-1,-1,-1,-1,-1] 0 [0,1,2,4,5,3,8,6,7,9,10,11,12,13], .E [-1,3,-1,-1,-1,-1,-1,-1,3,-1,-1,-1,-1] 0 [0,1,3,4,5,2,9,6,7,8,10,11,12,13], .E [3,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,-1,-1] 0 [0,2,3,4,5,1,10,6,7,8,9,11,12,13], .F 13453649510400000 13238020514616165, .D [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,-1] 13453649510400000 179504811717705282355200000000000 178099688215130922257743872000000 [-122305904640000,-122305904640000,-122305904640000,-122305904640000,-122305904640000,-122305904640000,-122305904640000,-122305904640000,-122305904640000,-122305904640000,101921587200000,-152882380800000,-152882380800000], .P, .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1] 0 [0,1,2,3,4,5,6,7,8,9,10,12,11,13], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3] 0 [0,1,2,3,4,5,6,7,8,9,10,13,11,12], .D [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1] 13453649510400000 179504811717705282355200000000000 178099688215130922257743872000000 [-81537269760000,-81537269760000,-81537269760000,-81537269760000,-81537269760000,-81537269760000,-81537269760000,-81537269760000,-81537269760000,-81537269760000,152882380800000,152882380800000,-101921587200000], .P, .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,3] 0 [0,1,2,3,4,5,6,7,8,9,10,11,13,12], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] 0 [0,1,2,3,4,5,6,7,8,9,10,12,13,11], .F 13257960062976000 13433415651363267, .P, .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,-1] 0 [0,1,2,3,4,5,6,7,8,10,9,11,12], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1] 0 [0,1,2,3,4,5,6,7,8,11,9,10,12], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3] 0 [0,1,2,3,4,5,6,7,8,12,9,10,11], .F 1017585126604800 977330300429832, .D [-1,-1,-1,3,3,-1,-1,-1,-1,-1,-1,-1] 1017585126604800 1029352392314009171137658880000 1000436520220797155892264960000 [-6522981580800,-6522981580800,-6522981580800,8697308774400,8697308774400,-6522981580800,-6522981580800,-6522981580800,-8153726976000,-8153726976000,-8153726976000,-8153726976000], .D [-1,-1,-1,3,-1,-1,3,-1,-1,-1,-1,-1,-1] 13526054605946880 181683638250257801589142899916800 177814728713986712782131481804800 [-78275778969600,-93930934763520,-93930934763520,109586090557440,-78275778969600,-78275778969600,109586090557440,-93930934763520,-93930934763520,-117413668454400,-117413668454400,-117413668454400,-117413668454400], .P, .E [-1,-1,3,-1,-1,-1,-1,3,-1,-1,-1,-1,-1] 0 [0,1,2,4,3,5,6,8,7,9,10,11,12,13], .E [-1,3,-1,-1,-1,-1,-1,-1,3,-1,-1,-1,-1] 0 [0,1,3,4,2,5,6,9,7,8,10,11,12,13]]
def c15_3 : List Instr := [.D [3,-1,-1,-1,3,3,-1,-1,-1,-1,-1,-1,-1] 13463433982771200 180651344851108609534659133440000 177814728713986712782131481804800 [104367705292800,-78275778969600,-78275778969600,-78275778969600,104367705292800,104367705292800,-78275778969600,-78275778969600,-78275778969600,-97844723712000,-97844723712000,-97844723712000,-97844723712000], .P, .D [-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1,-1] 13463433982771200 180651344851108609534659133440000 177814728713986712782131481804800 [-65229815808000,-78275778969600,-78275778969600,-78275778969600,-65229815808000,-65229815808000,-78275778969600,-78275778969600,-78275778969600,156551557939200,156551557939200,-97844723712000,-97844723712000], .P, .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,3,-1] 0 [0,1,2,3,4,5,6,7,8,9,10,12,11,13], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1] 0 [0,1,2,3,4,5,6,7,8,9,11,12,10,13], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,-1,3] 0 [0,1,2,3,4,5,6,7,8,9,10,13,11,12], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,3] 0 [0,1,2,3,4,5,6,7,8,9,11,13,10,12], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] 0 [0,1,2,3,4,5,6,7,8,9,12,13,10,11], .F 13252089379553280 13417863675771612, .P, .E [-1,-1,3,-1,-1,3,-1,-1,-1,-1,-1,-1] 0 [0,1,2,4,3,6,5,7,8,9,10,11,12], .E [-1,3,-1,-1,-1,-1,3,-1,-1,-1,-1,-1] 0 [0,1,3,4,2,7,5,6,8,9,10,11,12], .E [3,-1,-1,-1,-1,-1,-1,3,-1,-1,-1,-1] 0 [0,2,3,4,1,8,5,6,7,9,10,11,12], .F 1011062145024000 989981693704907, .D [-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1,-1] 1011062145024000 1019291849385014225534976000000 1003834606303465198180010914910 [-5435817984000,-5435817984000,-5435817984000,-5435817984000,-5435817984000,-5435817984000,-5435817984000,-5435817984000,12230590464000,12230590464000,-6794772480000,-6794772480000], .D [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] 13393855512576000 177804967634002212481400832000000 176674890709409874879681921024000 [-54358179840000,-76101451776000,-76101451776000,-76101451776000,-76101451776000,-76101451776000,-76101451776000,-76101451776000,-76101451776000,-81537269760000,-81537269760000,157638721536000,157638721536000], .P, .F 13306882424832000 13276955869070919, .D [3,-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1,-1] 13306882424832000 176674890709409874879681921024000 176674890709409874879681921024000 [97844723712000,-65229815808000,-65229815808000,-65229815808000,-65229815808000,-65229815808000,-65229815808000,-65229815808000,-65229815808000,146767085568000,146767085568000,-81537269760000,-81537269760000], .P, .P, .E [-1,-1,-1,-1,-1,-1,-1,-1,3,-1,3,-1] 0 [0,1,2,3,4,5,6,7,8,9,11,10,12], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1] 0 [0,1,2,3,4,5,6,7,8,10,11,9,12], .E [-1,-1,-1,-1,-1,-1,-1,-1,3,-1,-1,3] 0 [0,1,2,3,4,5,6,7,8,9,12,10,11], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,3] 0 [0,1,2,3,4,5,6,7,8,10,12,9,11], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] 0 [0,1,2,3,4,5,6,7,8,11,12,9,10], .F 994573497139200 1023078834854607, .P, .E [-1,-1,-1,-1,-1,-1,-1,3,-1,-1,-1] 0 [0,1,2,3,4,5,6,8,7,9,10,11], .E [-1,-1,-1,-1,-1,-1,-1,-1,3,-1,-1] 0 [0,1,2,3,4,5,6,9,7,8,10,11], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1] 0 [0,1,2,3,4,5,6,10,7,8,9,11], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3] 0 [0,1,2,3,4,5,6,11,7,8,9,10], .F 75666586337280 71482641478218, .D [-1,-1,3,3,-1,-1,-1,-1,-1,-1,-1] 75666586337280 5698200743166836483083468800 5460668460206163847658583558 [-434865438720,-434865438720,688536944640,688536944640,-434865438720,-434865438720,-543581798400,-543581798400,-543581798400,-543581798400,-543581798400], .E [-1,-1,-1,3,3,-1,-1,-1,-1,-1,-1,-1] 12 [0,1,2,3,8,9,10,11,12], .E [-1,-1,-1,3,-1,-1,-1,3,-1,-1,-1,-1] 0 [0,1,2,3,6,7,5,8,9,10,11,12], .E [-1,-1,-1,-1,3,-1,-1,3,-1,-1,-1,-1] 0 [0,1,2,3,6,7,4,8,9,10,11,12], .E [-1,-1,-1,3,-1,-1,-1,-1,3,-1,-1,-1] 0 [0,1,2,3,6,7,5,9,8,10,11,12], .E [-1,-1,-1,-1,3,-1,-1,-1,3,-1,-1,-1] 0 [0,1,2,3,6,7,4,9,8,10,11,12], .E [-1,-1,-1,3,-1,-1,-1,-1,-1,3,-1,-1] 0 [0,1,2,3,6,7,5,10,8,9,11,12], .E [-1,-1,-1,-1,3,-1,-1,-1,-1,3,-1,-1] 0 [0,1,2,3,6,7,4,10,8,9,11,12], .E [-1,-1,-1,3,-1,-1,-1,-1,-1,-1,3,-1] 0 [0,1,2,3,6,7,5,11,8,9,10,12], .E [-1,-1,-1,-1,3,-1,-1,-1,-1,-1,3,-1] 0 [0,1,2,3,6,7,4,11,8,9,10,12], .E [-1,-1,-1,3,-1,-1,-1,-1,-1,-1,-1,3] 0 [0,1,2,3,6,7,5,12,8,9,10,11], .E [-1,-1,-1,-1,3,-1,-1,-1,-1,-1,-1,3] 0 [0,1,2,3,6,7,4,12,8,9,10,11], .D [-1,-1,3,-1,-1,3,-1,-1,-1,-1,-1,-1] 1014454095446016 1023470378643643404445443686400 991659063981848975131117879296 [-5218385264640,-6262062317568,8871254949888,-5218385264640,-5218385264640,8871254949888,-6262062317568,-7827577896960,-7827577896960,-7827577896960,-7827577896960,-7827577896960], .D [-1,-1,3,-1,-1,-1,-1,3,-1,-1,-1,-1,-1] 13526054605946880 181124611671026239122714767917056 177267606471789830588955692630016 [-75144747810816,-75144747810816,112717121716224,-75144747810816,-75144747810816,-75144747810816,-75144747810816,112717121716224,-112717121716224,-112717121716224,-112717121716224,-112717121716224,-112717121716224], .P, .D [-1,3,-1,-1,3,3,-1,-1,-1,-1,-1,-1,-1] 13450909858136064 180362302699346835759403678826496 177267606471789830588955692630016 [-62620623175680,106455059398656,-75144747810816,-62620623175680,106455059398656,106455059398656,-62620623175680,-75144747810816,-93930934763520,-93930934763520,-93930934763520,-93930934763520,-93930934763520], .P, .E [3,-1,-1,3,-1,-1,3,-1,-1,-1,-1,-1,-1] 0 [0,2,1,3,5,4,7,6,8,9,10,11,12,13], .D [-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1,-1,-1] 13450909858136064 180362302699346835759403678826496 177267606471789830588955692630016 [-62620623175680,-62620623175680,-75144747810816,-62620623175680,-62620623175680,-62620623175680,-62620623175680,-75144747810816,159682589097984,159682589097984,-93930934763520,-93930934763520,-93930934763520], .P, .E [-1,-1,-1,-1,-1,-1,-1,-1,3,-1,3,-1,-1] 0 [0,1,2,3,4,5,6,7,8,9,11,10,12,13], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1,-1] 0 [0,1,2,3,4,5,6,7,8,10,11,9,12,13], .E [-1,-1,-1,-1,-1,-1,-1,-1,3,-1,-1,3,-1] 0 [0,1,2,3,4,5,6,7,8,9,12,10,11,13], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,3,-1] 0 [0,1,2,3,4,5,6,7,8,10,12,9,11,13], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1] 0 [0,1,2,3,4,5,6,7,8,11,12,9,10,13], .E [-1,-1,-1,-1,-1,-1,-1,-1,3,-1,-1,-1,3] 0 [0,1,2,3,4,5,6,7,8,9,13,10,11,12], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,-1,3] 0 [0,1,2,3,4,5,6,7,8,10,13,9,11,12], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,3] 0 [0,1,2,3,4,5,6,7,8,11,13,9,10,12], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] 0 [0,1,2,3,4,5,6,7,8,12,13,9,10,11], .F 13225475614703616 13403495771048867, .P, .E [-1,3,-1,-1,-1,-1,3,-1,-1,-1,-1,-1] 0 [0,1,3,2,4,5,7,6,8,9,10,11,12], .F 1007148356075520 986321198803035, .D [3,-1,-1,3,3,-1,-1,-1,-1,-1,-1,-1] 1007148356075520 1011624656668601235412510310400 996045794163397617487930006267 [8262443335680,-5218385264640,-5218385264640,8262443335680,8262443335680,-5218385264640,-5218385264640,-6522981580800,-6522981580800,-6522981580800,-6522981580800,-6522981580800], .D [-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1,-1,-1] 13369503048007680 178209873473190492967264478822400 175990987906663772138212184555520 [-52183852646400,-52183852646400,-73057393704960,-73057393704960,-52183852646400,-52183852646400,-73057393704960,-73057393704960,160465346887680,160465346887680,-91321742131200,-91321742131200,-91321742131200], .P, .E [-1,-1,-1,-1,-1,-1,-1,-1,3,-1,3,-1,-1] 0 [0,1,2,3,4,5,6,7,8,9,11,10,12,13], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1,-1] 0 [0,1,2,3,4,5,6,7,8,10,11,9,12,13], .E [-1,-1,-1,-1,-1,-1,-1,-1,3,-1,-1,3,-1] 0 [0,1,2,3,4,5,6,7,8,9,12,10,11,13], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,3,-1] 0 [0,1,2,3,4,5,6,7,8,10,12,9,11,13], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1] 0 [0,1,2,3,4,5,6,7,8,11,12,9,10,13], .E [-1,-1,-1,-1,-1,-1,-1,-1,3,-1,-1,-1,3] 0 [0,1,2,3,4,5,6,7,8,9,13,10,11,12], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,-1,3] 0 [0,1,2,3,4,5,6,7,8,10,13,9,11,12], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,3] 0 [0,1,2,3,4,5,6,7,8,11,13,9,10,12], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] 0 [0,1,2,3,4,5,6,7,8,12,13,9,10,11], .D [3,3,-1,-1,3,3,-1,-1,-1,-1,-1,-1,-1] 13275572113244160 175990987906663772138212184555520 175990987906663772138212184555520 [99149320028160,99149320028160,-62620623175680,-62620623175680,99149320028160,99149320028160,-62620623175680,-62620623175680,-78275778969600,-78275778969600,-78275778969600,-78275778969600,-78275778969600], .P, .P, .D [-1,-1,-1,-1,-1,-1,-1,3,3,-1,-1,-1] 1007148356075520 1011624656668601235412510310400 996045794163397617487930006267 [-4348654387200,-5218385264640,-5218385264640,-4348654387200,-4348654387200,-5218385264640,-5218385264640,12393665003520,12393665003520,-6522981580800,-6522981580800,-6522981580800], .D [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1] 13369503048007680 177095667587372503569215048908800 175990987906663772138212184555520 [-52183852646400,-60881161420800,-73057393704960,-73057393704960,-60881161420800,-60881161420800,-73057393704960,-73057393704960,-78275778969600,-78275778969600,160465346887680,160465346887680,-91321742131200], .P, .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,3] 0 [0,1,2,3,4,5,6,7,8,9,10,11,13,12], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] 0 [0,1,2,3,4,5,6,7,8,9,10,12,13,11], .F 13275572113244160 13256753562514207, .D [3,-1,-1,-1,-1,-1,-1,-1,3,3,-1,-1,-1] 13275572113244160 175990987906663772138212184555520 175990987906663772138212184555520 [99149320028160,-52183852646400,-62620623175680,-62620623175680,-52183852646400,-52183852646400,-62620623175680,-62620623175680,148723980042240,148723980042240,-78275778969600,-78275778969600,-78275778969600], .P, .P, .E [-1,-1,-1,-1,-1,-1,-1,3,-1,3,-1,-1] 0 [0,1,2,3,4,5,6,7,8,10,9,11,12], .E [-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1,-1] 0 [0,1,2,3,4,5,6,7,9,10,8,11,12], .E [-1,-1,-1,-1,-1,-1,-1,3,-1,-1,3,-1] 0 [0,1,2,3,4,5,6,7,8,11,9,10,12], .E [-1,-1,-1,-1,-1,-1,-1,-1,3,-1,3,-1] 0 [0,1,2,3,4,5,6,7,9,11,8,10,12], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1] 0 [0,1,2,3,4,5,6,7,10,11,8,9,12], .E [-1,-1,-1,-1,-1,-1,-1,3,-1,-1,-1,3] 0 [0,1,2,3,4,5,6,7,8,12,9,10,11], .E [-1,-1,-1,-1,-1,-1,-1,-1,3,-1,-1,3] 0 [0,1,2,3,4,5,6,7,9,12,8,10,11], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,3] 0 [0,1,2,3,4,5,6,7,10,12,8,9,11], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] 0 [0,1,2,3,4,5,6,7,11,12,8,9,10]]
def c15_4 : List Instr := [.F 991145307930624 1018428642663311, .P, .E [-1,3,-1,-1,3,-1,-1,-1,-1,-1,-1] 0 [0,1,3,2,5,4,6,7,8,9,10,11], .E [3,-1,-1,-1,-1,3,-1,-1,-1,-1,-1] 0 [0,2,3,1,6,4,5,7,8,9,10,11], .F 75014288179200 73363668383519, .D [-1,-1,-1,-1,-1,-1,3,3,-1,-1,-1] 75014288179200 5614010934518652484976640000 5529100620644882592864305264 [-362387865600,-362387865600,-362387865600,-362387865600,-362387865600,-362387865600,951268147200,951268147200,-452984832000,-452984832000,-452984832000], .D [-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1] 999465733324800 989072399008070761111879680000 989072399008070761111879680001 [-3623878656000,-5073430118400,-5073430118400,-5073430118400,-5073430118400,-5073430118400,-5073430118400,-5435817984000,-5435817984000,12411784396800,12411784396800,-6341787648000], .P, .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,3] 0 [0,1,2,3,4,5,6,7,8,9,10,12,11], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] 0 [0,1,2,3,4,5,6,7,8,9,11,12,10], .F 991493200281600 1000242919510277, .P, .E [-1,-1,-1,-1,-1,-1,3,-1,3,-1,-1] 0 [0,1,2,3,4,5,6,7,9,8,10,11], .E [-1,-1,-1,-1,-1,-1,-1,3,3,-1,-1] 0 [0,1,2,3,4,5,6,8,9,7,10,11], .E [-1,-1,-1,-1,-1,-1,3,-1,-1,3,-1] 0 [0,1,2,3,4,5,6,7,10,8,9,11], .E [-1,-1,-1,-1,-1,-1,-1,3,-1,3,-1] 0 [0,1,2,3,4,5,6,8,10,7,9,11], .E [-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1] 0 [0,1,2,3,4,5,6,9,10,7,8,11], .E [-1,-1,-1,-1,-1,-1,3,-1,-1,-1,3] 0 [0,1,2,3,4,5,6,7,11,8,9,10], .E [-1,-1,-1,-1,-1,-1,-1,3,-1,-1,3] 0 [0,1,2,3,4,5,6,8,11,7,9,10], .E [-1,-1,-1,-1,-1,-1,-1,-1,3,-1,3] 0 [0,1,2,3,4,5,6,9,11,7,8,10], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] 0 [0,1,2,3,4,5,6,10,11,7,8,9], .F 73878806200320 76798618795753, .P, .E [-1,-1,-1,-1,-1,3,-1,-1,-1,-1] 0 [0,1,2,3,4,6,5,7,8,9,10], .E [-1,-1,-1,-1,-1,-1,3,-1,-1,-1] 0 [0,1,2,3,4,7,5,6,8,9,10], .E [-1,-1,-1,-1,-1,-1,-1,3,-1,-1] 0 [0,1,2,3,4,8,5,6,7,9,10], .E [-1,-1,-1,-1,-1,-1,-1,-1,3,-1] 0 [0,1,2,3,4,9,5,6,7,8,10], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,3] 0 [0,1,2,3,4,10,5,6,7,8,9], .F 5566277615616 5179201018721, .D [-1,3,3,-1,-1,-1,-1,-1,-1,-1] 5566277615616 30862417406240133878906880 29169365672285343948460933 [-28991029248,53150220288,53150220288,-28991029248,-36238786560,-36238786560,-36238786560,-36238786560,-36238786560,-36238786560], .E [-1,-1,3,3,-1,-1,-1,-1,-1,-1,-1] 26 [0,1,2,6,7,8,9,10,11], .E [-1,-1,3,-1,-1,3,-1,-1,-1,-1,-1] 0 [0,1,2,5,4,6,7,8,9,10,11], .E [-1,-1,-1,3,-1,3,-1,-1,-1,-1,-1] 0 [0,1,2,5,3,6,7,8,9,10,11], .E [-1,-1,3,-1,-1,-1,3,-1,-1,-1,-1] 0 [0,1,2,5,4,7,6,8,9,10,11], .E [-1,-1,-1,3,-1,-1,3,-1,-1,-1,-1] 0 [0,1,2,5,3,7,6,8,9,10,11], .E [-1,-1,3,-1,-1,-1,-1,3,-1,-1,-1] 0 [0,1,2,5,4,8,6,7,9,10,11], .E [-1,-1,-1,3,-1,-1,-1,3,-1,-1,-1] 0 [0,1,2,5,3,8,6,7,9,10,11], .E [-1,-1,3,-1,-1,-1,-1,-1,3,-1,-1] 0 [0,1,2,5,4,9,6,7,8,10,11], .E [-1,-1,-1,3,-1,-1,-1,-1,3,-1,-1] 0 [0,1,2,5,3,9,6,7,8,10,11], .E [-1,-1,3,-1,-1,-1,-1,-1,-1,3,-1] 0 [0,1,2,5,4,10,6,7,8,9,11], .E [-1,-1,-1,3,-1,-1,-1,-1,-1,3,-1] 0 [0,1,2,5,3,10,6,7,8,9,11], .E [-1,-1,3,-1,-1,-1,-1,-1,-1,-1,3] 0 [0,1,2,5,4,11,6,7,8,9,10], .E [-1,-1,-1,3,-1,-1,-1,-1,-1,-1,3] 0 [0,1,2,5,3,11,6,7,8,9,10], .D [-1,3,-1,-1,3,-1,-1,-1,-1,-1,-1] 75144747810816 5577020368939393604470702080 5471222421968821931757891748 [-347892350976,695784701952,-347892350976,-347892350976,695784701952,-521838526464,-521838526464,-521838526464,-521838526464,-521838526464,-521838526464], .D [-1,3,-1,3,3,-1,-1,-1,-1,-1,-1,-1] 1001929970810880 1001354007243068121682714558464 987288256595877641820972946979 [-4174708211712,8349416423424,-4174708211712,8349416423424,8349416423424,-4174708211712,-6262062317568,-6262062317568,-6262062317568,-6262062317568,-6262062317568,-6262062317568], .D [-1,3,-1,3,-1,-1,3,-1,-1,-1,-1,-1,-1] 13325668611784704 177081550754563625729153732444160 175079117503002301816252535930880 [-50096498540544,108542413504512,-50096498540544,108542413504512,-50096498540544,-50096498540544,108542413504512,-87668872445952,-87668872445952,-87668872445952,-87668872445952,-87668872445952,-87668872445952], .P, .D [-1,-1,-1,-1,-1,-1,-1,3,3,-1,-1,-1,-1] 13325668611784704 177081550754563625729153732444160 175079117503002301816252535930880 [-50096498540544,-58445914963968,-50096498540544,-58445914963968,-50096498540544,-50096498540544,-58445914963968,162813620256768,162813620256768,-87668872445952,-87668872445952,-87668872445952,-87668872445952], .P, .E [-1,-1,-1,-1,-1,-1,-1,3,-1,3,-1,-1,-1] 0 [0,1,2,3,4,5,6,7,8,10,9,11,12,13], .E [-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1,-1,-1] 0 [0,1,2,3,4,5,6,7,9,10,8,11,12,13], .E [-1,-1,-1,-1,-1,-1,-1,3,-1,-1,3,-1,-1] 0 [0,1,2,3,4,5,6,7,8,11,9,10,12,13], .E [-1,-1,-1,-1,-1,-1,-1,-1,3,-1,3,-1,-1] 0 [0,1,2,3,4,5,6,7,9,11,8,10,12,13], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1,-1] 0 [0,1,2,3,4,5,6,7,10,11,8,9,12,13], .E [-1,-1,-1,-1,-1,-1,-1,3,-1,-1,-1,3,-1] 0 [0,1,2,3,4,5,6,7,8,12,9,10,11,13], .E [-1,-1,-1,-1,-1,-1,-1,-1,3,-1,-1,3,-1] 0 [0,1,2,3,4,5,6,7,9,12,8,10,11,13], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,3,-1] 0 [0,1,2,3,4,5,6,7,10,12,8,9,11,13], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1] 0 [0,1,2,3,4,5,6,7,11,12,8,9,10,13], .E [-1,-1,-1,-1,-1,-1,-1,3,-1,-1,-1,-1,3] 0 [0,1,2,3,4,5,6,7,8,13,9,10,11,12], .E [-1,-1,-1,-1,-1,-1,-1,-1,3,-1,-1,-1,3] 0 [0,1,2,3,4,5,6,7,9,13,8,10,11,12], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,-1,3] 0 [0,1,2,3,4,5,6,7,10,13,8,9,11,12], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,3] 0 [0,1,2,3,4,5,6,7,11,13,8,9,10,12], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] 0 [0,1,2,3,4,5,6,7,12,13,8,9,10,11], .F 13225475614703616 13238020514616165, .P, .E [3,-1,3,-1,-1,3,-1,-1,-1,-1,-1,-1] 0 [0,2,1,4,3,6,5,7,8,9,10,11,12], .D [-1,-1,-1,-1,-1,-1,3,3,-1,-1,-1,-1] 1001929970810880 1001354007243068121682714558464 987288256595877641820972946979 [-4174708211712,-4174708211712,-4174708211712,-4174708211712,-4174708211712,-4174708211712,12524124635136,12524124635136,-6262062317568,-6262062317568,-6262062317568,-6262062317568], .D [-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1,-1] 13325668611784704 177081550754563625729153732444160 175079117503002301816252535930880 [-50096498540544,-58445914963968,-58445914963968,-58445914963968,-58445914963968,-58445914963968,-58445914963968,-75144747810816,-75144747810816,162813620256768,162813620256768,-87668872445952,-87668872445952], .P, .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,3,-1] 0 [0,1,2,3,4,5,6,7,8,9,10,12,11,13], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1] 0 [0,1,2,3,4,5,6,7,8,9,11,12,10,13], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,-1,3] 0 [0,1,2,3,4,5,6,7,8,9,10,13,11,12], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,3] 0 [0,1,2,3,4,5,6,7,8,9,11,13,10,12], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] 0 [0,1,2,3,4,5,6,7,8,9,12,13,10,11], .F 13225475614703616 13238020514616165, .P, .E [-1,-1,-1,-1,-1,-1,3,-1,3,-1,-1,-1] 0 [0,1,2,3,4,5,6,7,9,8,10,11,12], .E [-1,-1,-1,-1,-1,-1,-1,3,3,-1,-1,-1] 0 [0,1,2,3,4,5,6,8,9,7,10,11,12], .E [-1,-1,-1,-1,-1,-1,3,-1,-1,3,-1,-1] 0 [0,1,2,3,4,5,6,7,10,8,9,11,12], .E [-1,-1,-1,-1,-1,-1,-1,3,-1,3,-1,-1] 0 [0,1,2,3,4,5,6,8,10,7,9,11,12], .E [-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1,-1] 0 [0,1,2,3,4,5,6,9,10,7,8,11,12], .E [-1,-1,-1,-1,-1,-1,3,-1,-1,-1,3,-1] 0 [0,1,2,3,4,5,6,7,11,8,9,10,12], .E [-1,-1,-1,-1,-1,-1,-1,3,-1,-1,3,-1] 0 [0,1,2,3,4,5,6,8,11,7,9,10,12], .E [-1,-1,-1,-1,-1,-1,-1,-1,3,-1,3,-1] 0 [0,1,2,3,4,5,6,9,11,7,8,10,12], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1] 0 [0,1,2,3,4,5,6,10,11,7,8,9,12], .E [-1,-1,-1,-1,-1,-1,3,-1,-1,-1,-1,3] 0 [0,1,2,3,4,5,6,7,12,8,9,10,11], .E [-1,-1,-1,-1,-1,-1,-1,3,-1,-1,-1,3] 0 [0,1,2,3,4,5,6,8,12,7,9,10,11], .E [-1,-1,-1,-1,-1,-1,-1,-1,3,-1,-1,3] 0 [0,1,2,3,4,5,6,9,12,7,8,10,11], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,3] 0 [0,1,2,3,4,5,6,10,12,7,8,9,11], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] 0 [0,1,2,3,4,5,6,11,12,7,8,9,10], .P, .F 74448963108864 73032406083691, .D [3,-1,3,3,-1,-1,-1,-1,-1,-1,-1] 74448963108864 5530545199198231991100112896 5461010156491445580122777009 [637802643456,-347892350976,637802643456,637802643456,-347892350976,-434865438720,-434865438720,-434865438720,-434865438720,-434865438720,-434865438720], .D [-1,-1,-1,-1,-1,-1,3,3,-1,-1,-1,-1] 993580554387456 984830147934679286395579662336 977138300006017387714050573326 [-3478923509760,-3478923509760,-4870492913664,-3478923509760,-3478923509760,-4870492913664,12524124635136,12524124635136,-6088116142080,-6088116142080,-6088116142080,-6088116142080], .D [-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1,-1] 13228258753511424 174521884305899408711155162546176 173620124857143949301117098131456 [-48704929136640,-48704929136640,-48704929136640,-68186900791296,-48704929136640,-48704929136640,-68186900791296,-73057393704960,-73057393704960,163161512607744,163161512607744,-85233625989120,-85233625989120], .P, .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,3,-1] 0 [0,1,2,3,4,5,6,7,8,9,10,12,11,13], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1] 0 [0,1,2,3,4,5,6,7,8,9,11,12,10,13], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,-1,3] 0 [0,1,2,3,4,5,6,7,8,9,10,13,11,12], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,3] 0 [0,1,2,3,4,5,6,7,8,9,11,13,10,12]]
def c15_5 : List Instr := [.E [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] 0 [0,1,2,3,4,5,6,7,8,9,12,13,10,11], .F 13125282617622528 13227915155444703, .P, .E [-1,-1,-1,-1,-1,-1,3,-1,3,-1,-1,-1] 0 [0,1,2,3,4,5,6,7,9,8,10,11,12], .E [-1,-1,-1,-1,-1,-1,-1,3,3,-1,-1,-1] 0 [0,1,2,3,4,5,6,8,9,7,10,11,12], .E [-1,-1,-1,-1,-1,-1,3,-1,-1,3,-1,-1] 0 [0,1,2,3,4,5,6,7,10,8,9,11,12], .E [-1,-1,-1,-1,-1,-1,-1,3,-1,3,-1,-1] 0 [0,1,2,3,4,5,6,8,10,7,9,11,12], .E [-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1,-1] 0 [0,1,2,3,4,5,6,9,10,7,8,11,12], .E [-1,-1,-1,-1,-1,-1,3,-1,-1,-1,3,-1] 0 [0,1,2,3,4,5,6,7,11,8,9,10,12], .E [-1,-1,-1,-1,-1,-1,-1,3,-1,-1,3,-1] 0 [0,1,2,3,4,5,6,8,11,7,9,10,12], .E [-1,-1,-1,-1,-1,-1,-1,-1,3,-1,3,-1] 0 [0,1,2,3,4,5,6,9,11,7,8,10,12], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1] 0 [0,1,2,3,4,5,6,10,11,7,8,9,12], .E [-1,-1,-1,-1,-1,-1,3,-1,-1,-1,-1,3] 0 [0,1,2,3,4,5,6,7,12,8,9,10,11], .E [-1,-1,-1,-1,-1,-1,-1,3,-1,-1,-1,3] 0 [0,1,2,3,4,5,6,8,12,7,9,10,11], .E [-1,-1,-1,-1,-1,-1,-1,-1,3,-1,-1,3] 0 [0,1,2,3,4,5,6,9,12,7,8,10,11], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,3] 0 [0,1,2,3,4,5,6,10,12,7,8,9,11], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] 0 [0,1,2,3,4,5,6,11,12,7,8,9,10], .F 985231137964032 997787432724221, .P, .D [-1,-1,-1,-1,-1,3,3,-1,-1,-1,-1] 74448963108864 5530545199198231991100112896 5461010156491445580122777009 [-289910292480,-347892350976,-289910292480,-289910292480,-347892350976,956703965184,956703965184,-434865438720,-434865438720,-434865438720,-434865438720], .D [-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1,-1] 993580554387456 984830147934679286395579662336 977138300006017387714050573326 [-3478923509760,-4058744094720,-4870492913664,-4058744094720,-4058744094720,-4870492913664,-5218385264640,-5218385264640,12524124635136,12524124635136,-6088116142080,-6088116142080], .D [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] 13228258753511424 173620124857143949301117098131456 173620124857143949301117098131456 [-48704929136640,-48704929136640,-56822417326080,-68186900791296,-56822417326080,-56822417326080,-68186900791296,-73057393704960,-73057393704960,-73057393704960,-73057393704960,163161512607744,163161512607744], .P, .F 13125282617622528 13227915155444703, .P, .E [-1,-1,-1,-1,-1,-1,-1,-1,3,-1,3,-1] 0 [0,1,2,3,4,5,6,7,8,9,11,10,12], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1] 0 [0,1,2,3,4,5,6,7,8,10,11,9,12], .E [-1,-1,-1,-1,-1,-1,-1,-1,3,-1,-1,3] 0 [0,1,2,3,4,5,6,7,8,9,12,10,11], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,3] 0 [0,1,2,3,4,5,6,7,8,10,12,9,11], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] 0 [0,1,2,3,4,5,6,7,8,11,12,9,10], .F 985231137964032 997787432724221, .P, .E [-1,-1,-1,-1,-1,3,-1,3,-1,-1,-1] 0 [0,1,2,3,4,5,6,8,7,9,10,11], .E [-1,-1,-1,-1,-1,-1,3,3,-1,-1,-1] 0 [0,1,2,3,4,5,7,8,6,9,10,11], .E [-1,-1,-1,-1,-1,3,-1,-1,3,-1,-1] 0 [0,1,2,3,4,5,6,9,7,8,10,11], .E [-1,-1,-1,-1,-1,-1,3,-1,3,-1,-1] 0 [0,1,2,3,4,5,7,9,6,8,10,11], .E [-1,-1,-1,-1,-1,-1,-1,3,3,-1,-1] 0 [0,1,2,3,4,5,8,9,6,7,10,11], .E [-1,-1,-1,-1,-1,3,-1,-1,-1,3,-1] 0 [0,1,2,3,4,5,6,10,7,8,9,11], .E [-1,-1,-1,-1,-1,-1,3,-1,-1,3,-1] 0 [0,1,2,3,4,5,7,10,6,8,9,11], .E [-1,-1,-1,-1,-1,-1,-1,3,-1,3,-1] 0 [0,1,2,3,4,5,8,10,6,7,9,11], .E [-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1] 0 [0,1,2,3,4,5,9,10,6,7,8,11], .E [-1,-1,-1,-1,-1,3,-1,-1,-1,-1,3] 0 [0,1,2,3,4,5,6,11,7,8,9,10], .E [-1,-1,-1,-1,-1,-1,3,-1,-1,-1,3] 0 [0,1,2,3,4,5,7,11,6,8,9,10], .E [-1,-1,-1,-1,-1,-1,-1,3,-1,-1,3] 0 [0,1,2,3,4,5,8,11,6,7,9,10], .E [-1,-1,-1,-1,-1,-1,-1,-1,3,-1,3] 0 [0,1,2,3,4,5,9,11,6,7,8,10], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] 0 [0,1,2,3,4,5,10,11,6,7,8,9], .F 73347303997440 76372868661124, .P, .E [3,-1,-1,3,-1,-1,-1,-1,-1,-1] 0 [0,2,1,4,3,5,6,7,8,9,10], .F 5508295557120 5400740103343, .D [-1,-1,-1,-1,3,3,-1,-1,-1,-1] 5508295557120 30282953293417209554534400 29921216291475064874910911 [-24159191040,-24159191040,-24159191040,-24159191040,72477573120,72477573120,-30198988800,-30198988800,-30198988800,-30198988800], .D [-1,-1,-1,-1,-1,-1,-1,3,3,-1,-1] 73733851054080 5425240927635792887965286400 5394416336995725054615095322 [-241591910400,-338228674560,-338228674560,-338228674560,-338228674560,-362387865600,-362387865600,954288046080,954288046080,-422785843200,-422785843200], .D [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] 984921900318720 960047998809849681538763980800 960047998809849681538763980801 [-3382286745600,-3382286745600,-4735201443840,-4735201443840,-4735201443840,-4735201443840,-5073430118400,-5073430118400,-5073430118400,-5073430118400,12514460958720,12514460958720], .P, .P, .E [-1,-1,-1,-1,-1,-1,-1,3,-1,3,-1] 0 [0,1,2,3,4,5,6,7,8,10,9,11], .E [-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1] 0 [0,1,2,3,4,5,6,7,9,10,8,11], .E [-1,-1,-1,-1,-1,-1,-1,3,-1,-1,3] 0 [0,1,2,3,4,5,6,7,8,11,9,10], .E [-1,-1,-1,-1,-1,-1,-1,-1,3,-1,3] 0 [0,1,2,3,4,5,6,7,9,11,8,10], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] 0 [0,1,2,3,4,5,6,7,10,11,8,9], .F 73057393704960 74895575367377, .P, .E [-1,-1,-1,-1,3,-1,3,-1,-1,-1] 0 [0,1,2,3,4,5,7,6,8,9,10], .E [-1,-1,-1,-1,-1,3,3,-1,-1,-1] 0 [0,1,2,3,4,6,7,5,8,9,10], .E [-1,-1,-1,-1,3,-1,-1,3,-1,-1] 0 [0,1,2,3,4,5,8,6,7,9,10], .E [-1,-1,-1,-1,-1,3,-1,3,-1,-1] 0 [0,1,2,3,4,6,8,5,7,9,10], .E [-1,-1,-1,-1,-1,-1,3,3,-1,-1] 0 [0,1,2,3,4,7,8,5,6,9,10], .E [-1,-1,-1,-1,3,-1,-1,-1,3,-1] 0 [0,1,2,3,4,5,9,6,7,8,10], .E [-1,-1,-1,-1,-1,3,-1,-1,3,-1] 0 [0,1,2,3,4,6,9,5,7,8,10], .E [-1,-1,-1,-1,-1,-1,3,-1,3,-1] 0 [0,1,2,3,4,7,9,5,6,8,10], .E [-1,-1,-1,-1,-1,-1,-1,3,3,-1] 0 [0,1,2,3,4,8,9,5,6,7,10], .E [-1,-1,-1,-1,3,-1,-1,-1,-1,3] 0 [0,1,2,3,4,5,10,6,7,8,9], .E [-1,-1,-1,-1,-1,3,-1,-1,-1,3] 0 [0,1,2,3,4,6,10,5,7,8,9], .E [-1,-1,-1,-1,-1,-1,3,-1,-1,3] 0 [0,1,2,3,4,7,10,5,6,8,9], .E [-1,-1,-1,-1,-1,-1,-1,3,-1,3] 0 [0,1,2,3,4,8,10,5,6,7,9], .E [-1,-1,-1,-1,-1,-1,-1,-1,3,3] 0 [0,1,2,3,4,9,10,5,6,7,8], .F 5430180839424 5718275122365, .P, .E [-1,-1,-1,3,-1,-1,-1,-1,-1] 0 [0,1,2,4,3,5,6,7,8,9], .E [-1,-1,-1,-1,3,-1,-1,-1,-1] 0 [0,1,2,5,3,4,6,7,8,9], .E [-1,-1,-1,-1,-1,3,-1,-1,-1] 0 [0,1,2,6,3,4,5,7,8,9], .E [-1,-1,-1,-1,-1,-1,3,-1,-1] 0 [0,1,2,7,3,4,5,6,8,9], .E [-1,-1,-1,-1,-1,-1,-1,3,-1] 0 [0,1,2,8,3,4,5,6,7,9], .E [-1,-1,-1,-1,-1,-1,-1,-1,3] 0 [0,1,2,9,3,4,5,6,7,8], .F 405874409472 372608638319, .D [3,3,-1,-1,-1,-1,-1,-1,-1] 405874409472 162399370217415858192384 160118157510985299816856 [4026531840,4026531840,-2415919104,-2415919104,-2415919104,-2415919104,-2415919104,-2415919104,-2415919104], .D [3,3,3,-1,-1,-1,-1,-1,-1,-1] 5450313498624 29652126527564050197381120 29448323556745280005479690 [48318382080,48318382080,48318382080,-28991029248,-28991029248,-28991029248,-28991029248,-28991029248,-28991029248,-28991029248], .D [-1,-1,-1,-1,3,3,-1,-1,-1,-1,-1] 73057393704960 5326839796640617373236199424 5321701481617227544245253478 [-231928233984,-231928233984,-231928233984,-231928233984,956703965184,956703965184,-405874409472,-405874409472,-405874409472,-405874409472,-405874409472], .D [-1,-1,-1,-1,-1,-1,-1,3,3,-1,-1,-1] 977345578008576 953137955102018829544618721280 953137955102018829544618721281 [-3246995275776,-3246995275776,-3246995275776,-3246995275776,-3246995275776,-4870492913664,-4870492913664,12582106693632,12582106693632,-5682241732608,-5682241732608,-5682241732608], .P, .E [-1,-1,-1,-1,-1,-1,-1,3,-1,3,-1,-1] 0 [0,1,2,3,4,5,6,7,8,10,9,11,12], .E [-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1,-1] 0 [0,1,2,3,4,5,6,7,9,10,8,11,12], .E [-1,-1,-1,-1,-1,-1,-1,3,-1,-1,3,-1] 0 [0,1,2,3,4,5,6,7,8,11,9,10,12], .E [-1,-1,-1,-1,-1,-1,-1,-1,3,-1,3,-1] 0 [0,1,2,3,4,5,6,7,9,11,8,10,12], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1] 0 [0,1,2,3,4,5,6,7,10,11,8,9,12], .E [-1,-1,-1,-1,-1,-1,-1,3,-1,-1,-1,3] 0 [0,1,2,3,4,5,6,7,8,12,9,10,11], .E [-1,-1,-1,-1,-1,-1,-1,-1,3,-1,-1,3] 0 [0,1,2,3,4,5,6,7,9,12,8,10,11], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,3] 0 [0,1,2,3,4,5,6,7,10,12,8,9,11], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] 0 [0,1,2,3,4,5,6,7,11,12,8,9,10], .P]
def c15_6 : List Instr := [.E [-1,-1,-1,-1,3,-1,3,-1,-1,-1,-1] 0 [0,1,2,3,4,5,7,6,8,9,10,11], .E [-1,-1,-1,-1,-1,3,3,-1,-1,-1,-1] 0 [0,1,2,3,4,6,7,5,8,9,10,11], .E [-1,-1,-1,-1,3,-1,-1,3,-1,-1,-1] 0 [0,1,2,3,4,5,8,6,7,9,10,11], .E [-1,-1,-1,-1,-1,3,-1,3,-1,-1,-1] 0 [0,1,2,3,4,6,8,5,7,9,10,11], .E [-1,-1,-1,-1,-1,-1,3,3,-1,-1,-1] 0 [0,1,2,3,4,7,8,5,6,9,10,11], .E [-1,-1,-1,-1,3,-1,-1,-1,3,-1,-1] 0 [0,1,2,3,4,5,9,6,7,8,10,11], .E [-1,-1,-1,-1,-1,3,-1,-1,3,-1,-1] 0 [0,1,2,3,4,6,9,5,7,8,10,11], .E [-1,-1,-1,-1,-1,-1,3,-1,3,-1,-1] 0 [0,1,2,3,4,7,9,5,6,8,10,11], .E [-1,-1,-1,-1,-1,-1,-1,3,3,-1,-1] 0 [0,1,2,3,4,8,9,5,6,7,10,11], .E [-1,-1,-1,-1,3,-1,-1,-1,-1,3,-1] 0 [0,1,2,3,4,5,10,6,7,8,9,11], .E [-1,-1,-1,-1,-1,3,-1,-1,-1,3,-1] 0 [0,1,2,3,4,6,10,5,7,8,9,11], .E [-1,-1,-1,-1,-1,-1,3,-1,-1,3,-1] 0 [0,1,2,3,4,7,10,5,6,8,9,11], .E [-1,-1,-1,-1,-1,-1,-1,3,-1,3,-1] 0 [0,1,2,3,4,8,10,5,6,7,9,11], .E [-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1] 0 [0,1,2,3,4,9,10,5,6,7,8,11], .E [-1,-1,-1,-1,3,-1,-1,-1,-1,-1,3] 0 [0,1,2,3,4,5,11,6,7,8,9,10], .E [-1,-1,-1,-1,-1,3,-1,-1,-1,-1,3] 0 [0,1,2,3,4,6,11,5,7,8,9,10], .E [-1,-1,-1,-1,-1,-1,3,-1,-1,-1,3] 0 [0,1,2,3,4,7,11,5,6,8,9,10], .E [-1,-1,-1,-1,-1,-1,-1,3,-1,-1,3] 0 [0,1,2,3,4,8,11,5,6,7,9,10], .E [-1,-1,-1,-1,-1,-1,-1,-1,3,-1,3] 0 [0,1,2,3,4,9,11,5,6,7,8,10], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] 0 [0,1,2,3,4,10,11,5,6,7,8,9], .P, .D [-1,-1,-1,3,3,-1,-1,-1,-1,-1] 5450313498624 29652126527564050197381120 29448323556745280005479690 [-19327352832,-19327352832,-19327352832,72477573120,72477573120,-28991029248,-28991029248,-28991029248,-28991029248,-28991029248], .D [-1,-1,-1,-1,-1,-1,3,3,-1,-1,-1] 73057393704960 5326839796640617373236199424 5321701481617227544245253478 [-231928233984,-270582939648,-270582939648,-270582939648,-347892350976,-347892350976,956703965184,956703965184,-405874409472,-405874409472,-405874409472], .D [-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1] 977345578008576 945072576686521407890931056640 945072576686521407890931056641 [-3246995275776,-3246995275776,-3788161155072,-3788161155072,-3788161155072,-4870492913664,-4870492913664,-4870492913664,-4870492913664,12582106693632,12582106693632,-5682241732608], .P, .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,3] 0 [0,1,2,3,4,5,6,7,8,9,10,12,11], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] 0 [0,1,2,3,4,5,6,7,8,9,11,12,10], .P, .E [-1,-1,-1,-1,-1,-1,3,-1,3,-1,-1] 0 [0,1,2,3,4,5,6,7,9,8,10,11], .E [-1,-1,-1,-1,-1,-1,-1,3,3,-1,-1] 0 [0,1,2,3,4,5,6,8,9,7,10,11], .E [-1,-1,-1,-1,-1,-1,3,-1,-1,3,-1] 0 [0,1,2,3,4,5,6,7,10,8,9,11], .E [-1,-1,-1,-1,-1,-1,-1,3,-1,3,-1] 0 [0,1,2,3,4,5,6,8,10,7,9,11], .E [-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1] 0 [0,1,2,3,4,5,6,9,10,7,8,11], .E [-1,-1,-1,-1,-1,-1,3,-1,-1,-1,3] 0 [0,1,2,3,4,5,6,7,11,8,9,10], .E [-1,-1,-1,-1,-1,-1,-1,3,-1,-1,3] 0 [0,1,2,3,4,5,6,8,11,7,9,10], .E [-1,-1,-1,-1,-1,-1,-1,-1,3,-1,3] 0 [0,1,2,3,4,5,6,9,11,7,8,10], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] 0 [0,1,2,3,4,5,6,10,11,7,8,9], .P, .E [-1,-1,-1,3,-1,3,-1,-1,-1,-1] 0 [0,1,2,3,4,6,5,7,8,9,10], .E [-1,-1,-1,-1,3,3,-1,-1,-1,-1] 0 [0,1,2,3,5,6,4,7,8,9,10], .E [-1,-1,-1,3,-1,-1,3,-1,-1,-1] 0 [0,1,2,3,4,7,5,6,8,9,10], .E [-1,-1,-1,-1,3,-1,3,-1,-1,-1] 0 [0,1,2,3,5,7,4,6,8,9,10], .E [-1,-1,-1,-1,-1,3,3,-1,-1,-1] 0 [0,1,2,3,6,7,4,5,8,9,10], .E [-1,-1,-1,3,-1,-1,-1,3,-1,-1] 0 [0,1,2,3,4,8,5,6,7,9,10], .E [-1,-1,-1,-1,3,-1,-1,3,-1,-1] 0 [0,1,2,3,5,8,4,6,7,9,10], .E [-1,-1,-1,-1,-1,3,-1,3,-1,-1] 0 [0,1,2,3,6,8,4,5,7,9,10], .E [-1,-1,-1,-1,-1,-1,3,3,-1,-1] 0 [0,1,2,3,7,8,4,5,6,9,10], .E [-1,-1,-1,3,-1,-1,-1,-1,3,-1] 0 [0,1,2,3,4,9,5,6,7,8,10], .E [-1,-1,-1,-1,3,-1,-1,-1,3,-1] 0 [0,1,2,3,5,9,4,6,7,8,10], .E [-1,-1,-1,-1,-1,3,-1,-1,3,-1] 0 [0,1,2,3,6,9,4,5,7,8,10], .E [-1,-1,-1,-1,-1,-1,3,-1,3,-1] 0 [0,1,2,3,7,9,4,5,6,8,10], .E [-1,-1,-1,-1,-1,-1,-1,3,3,-1] 0 [0,1,2,3,8,9,4,5,6,7,10], .E [-1,-1,-1,3,-1,-1,-1,-1,-1,3] 0 [0,1,2,3,4,10,5,6,7,8,9], .E [-1,-1,-1,-1,3,-1,-1,-1,-1,3] 0 [0,1,2,3,5,10,4,6,7,8,9], .E [-1,-1,-1,-1,-1,3,-1,-1,-1,3] 0 [0,1,2,3,6,10,4,5,7,8,9], .E [-1,-1,-1,-1,-1,-1,3,-1,-1,3] 0 [0,1,2,3,7,10,4,5,6,8,9], .E [-1,-1,-1,-1,-1,-1,-1,3,-1,3] 0 [0,1,2,3,8,10,4,5,6,7,9], .E [-1,-1,-1,-1,-1,-1,-1,-1,3,3] 0 [0,1,2,3,9,10,4,5,6,7,8], .P, .F 401042571264 395602372531, .D [-1,-1,3,3,-1,-1,-1,-1,-1] 401042571264 160575736627503977988096 159681086961328884056686 [-1610612736,-1610612736,5435817984,5435817984,-2013265920,-2013265920,-2013265920,-2013265920,-2013265920], .D [-1,-1,-1,-1,-1,3,3,-1,-1,-1] 5389110214656 28991665067356476445556736 28991665067356476445556737 [-16106127360,-22548578304,-22548578304,-24159191040,-24159191040,72074919936,72074919936,-28185722880,-28185722880,-28185722880], .P, .E [-1,-1,-1,-1,-1,3,-1,3,-1,-1] 0 [0,1,2,3,4,5,6,8,7,9,10], .E [-1,-1,-1,-1,-1,-1,3,3,-1,-1] 0 [0,1,2,3,4,5,7,8,6,9,10], .E [-1,-1,-1,-1,-1,3,-1,-1,3,-1] 0 [0,1,2,3,4,5,6,9,7,8,10], .E [-1,-1,-1,-1,-1,-1,3,-1,3,-1] 0 [0,1,2,3,4,5,7,9,6,8,10], .E [-1,-1,-1,-1,-1,-1,-1,3,3,-1] 0 [0,1,2,3,4,5,8,9,6,7,10], .E [-1,-1,-1,-1,-1,3,-1,-1,-1,3] 0 [0,1,2,3,4,5,6,10,7,8,9], .E [-1,-1,-1,-1,-1,-1,3,-1,-1,3] 0 [0,1,2,3,4,5,7,10,6,8,9], .E [-1,-1,-1,-1,-1,-1,-1,3,-1,3] 0 [0,1,2,3,4,5,8,10,6,7,9], .E [-1,-1,-1,-1,-1,-1,-1,-1,3,3] 0 [0,1,2,3,4,5,9,10,6,7,8], .P, .E [-1,-1,3,-1,3,-1,-1,-1,-1] 0 [0,1,2,3,5,4,6,7,8,9], .E [-1,-1,-1,3,3,-1,-1,-1,-1] 0 [0,1,2,4,5,3,6,7,8,9], .E [-1,-1,3,-1,-1,3,-1,-1,-1] 0 [0,1,2,3,6,4,5,7,8,9], .E [-1,-1,-1,3,-1,3,-1,-1,-1] 0 [0,1,2,4,6,3,5,7,8,9], .E [-1,-1,-1,-1,3,3,-1,-1,-1] 0 [0,1,2,5,6,3,4,7,8,9], .E [-1,-1,3,-1,-1,-1,3,-1,-1] 0 [0,1,2,3,7,4,5,6,8,9], .E [-1,-1,-1,3,-1,-1,3,-1,-1] 0 [0,1,2,4,7,3,5,6,8,9], .E [-1,-1,-1,-1,3,-1,3,-1,-1] 0 [0,1,2,5,7,3,4,6,8,9], .E [-1,-1,-1,-1,-1,3,3,-1,-1] 0 [0,1,2,6,7,3,4,5,8,9], .E [-1,-1,3,-1,-1,-1,-1,3,-1] 0 [0,1,2,3,8,4,5,6,7,9], .E [-1,-1,-1,3,-1,-1,-1,3,-1] 0 [0,1,2,4,8,3,5,6,7,9], .E [-1,-1,-1,-1,3,-1,-1,3,-1] 0 [0,1,2,5,8,3,4,6,7,9], .E [-1,-1,-1,-1,-1,3,-1,3,-1] 0 [0,1,2,6,8,3,4,5,7,9], .E [-1,-1,-1,-1,-1,-1,3,3,-1] 0 [0,1,2,7,8,3,4,5,6,9], .E [-1,-1,3,-1,-1,-1,-1,-1,3] 0 [0,1,2,3,9,4,5,6,7,8], .E [-1,-1,-1,3,-1,-1,-1,-1,3] 0 [0,1,2,4,9,3,5,6,7,8], .E [-1,-1,-1,-1,3,-1,-1,-1,3] 0 [0,1,2,5,9,3,4,6,7,8], .E [-1,-1,-1,-1,-1,3,-1,-1,3] 0 [0,1,2,6,9,3,4,5,7,8], .E [-1,-1,-1,-1,-1,-1,3,-1,3] 0 [0,1,2,7,9,3,4,5,6,8], .E [-1,-1,-1,-1,-1,-1,-1,3,3] 0 [0,1,2,8,9,3,4,5,6,7], .F 395673862144 423179340389, .P, .E [-1,3,-1,-1,-1,-1,-1,-1] 0 [0,2,1,3,4,5,6,7,8], .E [-1,-1,3,-1,-1,-1,-1,-1] 0 [0,3,1,2,4,5,6,7,8], .E [-1,-1,-1,3,-1,-1,-1,-1] 0 [0,4,1,2,3,5,6,7,8], .E [-1,-1,-1,-1,3,-1,-1,-1] 0 [0,5,1,2,3,4,6,7,8], .E [-1,-1,-1,-1,-1,3,-1,-1] 0 [0,6,1,2,3,4,5,7,8]]
def c15_7 : List Instr := [.E [-1,-1,-1,-1,-1,-1,3,-1] 0 [0,7,1,2,3,4,5,6,8], .E [-1,-1,-1,-1,-1,-1,-1,3] 0 [0,8,1,2,3,4,5,6,7], .F 28991029248 28866515965, .D [3,3,-1,-1,-1,-1,-1,-1] 28991029248 839326855353784598528 839326855353784598529 [402653184,402653184,-134217728,-134217728,-134217728,-134217728,-134217728,-134217728], .P, .E [3,-1,3,-1,-1,-1,-1,-1] 0 [0,1,3,2,4,5,6,7,8], .E [-1,3,3,-1,-1,-1,-1,-1] 0 [0,2,3,1,4,5,6,7,8], .E [3,-1,-1,3,-1,-1,-1,-1] 0 [0,1,4,2,3,5,6,7,8], .E [-1,3,-1,3,-1,-1,-1,-1] 0 [0,2,4,1,3,5,6,7,8], .E [-1,-1,3,3,-1,-1,-1,-1] 0 [0,3,4,1,2,5,6,7,8], .E [3,-1,-1,-1,3,-1,-1,-1] 0 [0,1,5,2,3,4,6,7,8], .E [-1,3,-1,-1,3,-1,-1,-1] 0 [0,2,5,1,3,4,6,7,8], .E [-1,-1,3,-1,3,-1,-1,-1] 0 [0,3,5,1,2,4,6,7,8], .E [-1,-1,-1,3,3,-1,-1,-1] 0 [0,4,5,1,2,3,6,7,8], .E [3,-1,-1,-1,-1,3,-1,-1] 0 [0,1,6,2,3,4,5,7,8], .E [-1,3,-1,-1,-1,3,-1,-1] 0 [0,2,6,1,3,4,5,7,8], .E [-1,-1,3,-1,-1,3,-1,-1] 0 [0,3,6,1,2,4,5,7,8], .E [-1,-1,-1,3,-1,3,-1,-1] 0 [0,4,6,1,2,3,5,7,8], .E [-1,-1,-1,-1,3,3,-1,-1] 0 [0,5,6,1,2,3,4,7,8], .E [3,-1,-1,-1,-1,-1,3,-1] 0 [0,1,7,2,3,4,5,6,8], .E [-1,3,-1,-1,-1,-1,3,-1] 0 [0,2,7,1,3,4,5,6,8], .E [-1,-1,3,-1,-1,-1,3,-1] 0 [0,3,7,1,2,4,5,6,8], .E [-1,-1,-1,3,-1,-1,3,-1] 0 [0,4,7,1,2,3,5,6,8], .E [-1,-1,-1,-1,3,-1,3,-1] 0 [0,5,7,1,2,3,4,6,8], .E [-1,-1,-1,-1,-1,3,3,-1] 0 [0,6,7,1,2,3,4,5,8], .E [3,-1,-1,-1,-1,-1,-1,3] 0 [0,1,8,2,3,4,5,6,7], .E [-1,3,-1,-1,-1,-1,-1,3] 0 [0,2,8,1,3,4,5,6,7], .E [-1,-1,3,-1,-1,-1,-1,3] 0 [0,3,8,1,2,4,5,6,7], .E [-1,-1,-1,3,-1,-1,-1,3] 0 [0,4,8,1,2,3,5,6,7], .E [-1,-1,-1,-1,3,-1,-1,3] 0 [0,5,8,1,2,3,4,6,7], .E [-1,-1,-1,-1,-1,3,-1,3] 0 [0,6,8,1,2,3,4,5,7], .E [-1,-1,-1,-1,-1,-1,3,3] 0 [0,7,8,1,2,3,4,5,6], .P, .F 2113929216 1657680128, .D [3,-1,-1,-1,-1,-1,-1] 2113929216 4445897257144811520 3613432382382251058 [25165824,-12582912,-12582912,-12582912,-12582912,-12582912,-12582912], .E [-1,-5,-1,-1,-1,-1,-1,-1] 0 [0,1,3,4,5,6,7,8], .E [-1,3,-1,-1,-1,-1,-1,-1] 0 [0,1,3,4,5,6,7,8], .D [-1,-1,3,-1,-1,-1,-1,-1] 29444014080 861820083692686540800 725841270487887709431 [-150994944,-150994944,339738624,-188743680,-188743680,-188743680,-188743680,-188743680], .E [-1,-1,-1,-5,-1,-1,-1,-1,-1] 0 [0,1,2,5,6,7,8,9], .E [-1,3,-1,-5,-1,-1,-1,-1,-1] 0 [0,1,3,5,6,7,8,9], .E [-1,-1,3,-5,-1,-1,-1,-1,-1] 0 [0,1,2,5,6,7,8,9], .E [-1,-1,-5,3,-1,-1,-1,-1,-1] 0 [0,1,2,5,6,7,8,9], .E [-1,-5,-1,3,-1,-1,-1,-1,-1] 0 [0,1,3,5,6,7,8,9], .E [-1,-1,-1,3,-1,-1,-1,-1,-1] 0 [0,1,2,5,6,7,8,9], .E [-1,3,-1,3,-1,-1,-1,-1,-1] 0 [0,1,3,5,6,7,8,9], .E [-1,-1,3,3,-1,-1,-1,-1,-1] 0 [0,1,2,5,6,7,8,9], .D [-1,-1,-1,-1,3,-1,-1,-1,-1] 407686348800 165053935671501127680000 143940565657769146739831 [-2264924160,-2264924160,-2264924160,-2264924160,4529848320,-2831155200,-2831155200,-2831155200,-2831155200], .E [-1,-1,-1,-1,-1,3,-1,-1,-1,-1] 0 [0,1,2,3,7,8,9,10], .E [-1,3,-1,-1,-1,3,-1,-1,-1,-1] 0 [0,1,3,5,7,8,9,10], .E [-1,-1,3,-1,-1,3,-1,-1,-1,-1] 0 [0,1,2,4,7,8,9,10], .E [-1,3,3,-1,-1,3,-1,-1,-1,-1] 0 [0,1,4,5,7,8,9,10], .E [-1,-1,-1,3,-1,3,-1,-1,-1,-1] 0 [0,1,2,3,7,8,9,10], .E [-1,3,-1,3,-1,3,-1,-1,-1,-1] 0 [0,1,3,5,7,8,9,10], .E [-1,-1,-1,-1,3,3,-1,-1,-1,-1] 0 [0,1,2,3,7,8,9,10], .E [-1,-1,3,-1,3,3,-1,-1,-1,-1] 0 [0,1,2,4,7,8,9,10], .E [-1,-1,-1,3,3,3,-1,-1,-1,-1] 0 [0,1,2,3,7,8,9,10], .D [-1,-1,-1,-1,-1,-1,3,-1,-1,-1] 5605687296000 31164029812101611520000000 28094896001699467558525286 [-33973862400,-33973862400,-33973862400,-33973862400,-33973862400,-33973862400,59454259200,-42467328000,-42467328000,-42467328000], .E [-1,-1,-1,-1,-1,-1,-1,3,-1,-1,-1] 0 [0,1,2,3,4,9,10,11], .E [-1,3,-1,-1,-1,-1,-1,3,-1,-1,-1] 0 [0,1,3,4,7,9,10,11], .E [-1,-1,3,-1,-1,-1,-1,3,-1,-1,-1] 0 [0,1,2,4,6,9,10,11], .E [-1,3,3,-1,-1,-1,-1,3,-1,-1,-1] 0 [0,1,4,6,7,9,10,11], .E [-1,-1,-1,3,-1,-1,-1,3,-1,-1,-1] 0 [0,1,2,3,5,9,10,11], .E [-1,3,-1,3,-1,-1,-1,3,-1,-1,-1] 0 [0,1,3,5,7,9,10,11], .E [-1,-1,3,3,-1,-1,-1,3,-1,-1,-1] 0 [0,1,2,5,6,9,10,11], .E [-1,-1,-1,-1,3,-1,-1,3,-1,-1,-1] 0 [0,1,2,3,4,9,10,11], .E [-1,3,-1,-1,3,-1,-1,3,-1,-1,-1] 0 [0,1,3,4,7,9,10,11], .E [-1,-1,3,-1,3,-1,-1,3,-1,-1,-1] 0 [0,1,2,4,6,9,10,11], .E [-1,-1,-1,-1,-1,3,-1,3,-1,-1,-1] 0 [0,1,2,3,4,9,10,11], .E [-1,3,-1,-1,-1,3,-1,3,-1,-1,-1] 0 [0,1,3,4,7,9,10,11], .E [-1,-1,-1,3,-1,3,-1,3,-1,-1,-1] 0 [0,1,2,3,5,9,10,11], .E [-1,-1,-1,-1,3,3,-1,3,-1,-1,-1] 0 [0,1,2,3,4,9,10,11], .E [-1,-1,-1,-1,-1,-1,3,3,-1,-1,-1] 0 [0,1,2,3,4,9,10,11], .E [-1,-1,3,-1,-1,-1,3,3,-1,-1,-1] 0 [0,1,2,4,6,9,10,11], .E [-1,-1,-1,3,-1,-1,3,3,-1,-1,-1] 0 [0,1,2,3,5,9,10,11], .E [-1,-1,-1,-1,3,-1,3,3,-1,-1,-1] 0 [0,1,2,3,4,9,10,11], .E [-1,-1,-1,-1,-1,3,3,3,-1,-1,-1] 0 [0,1,2,3,4,9,10,11], .D [-1,-1,-1,-1,-1,-1,-1,-1,3,-1,-1] 76441190400000 5784823033871361638400000000 5374750535984746625062229334 [-509607936000,-509607936000,-509607936000,-509607936000,-509607936000,-509607936000,-509607936000,-509607936000,764411904000,-637009920000,-637009920000], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,-1] 0 [0,1,2,3,4,5,11,12], .E [-1,3,-1,-1,-1,-1,-1,-1,-1,3,-1,-1] 0 [0,1,3,4,5,9,11,12], .E [-1,-1,3,-1,-1,-1,-1,-1,-1,3,-1,-1] 0 [0,1,2,4,5,8,11,12], .E [-1,-1,-1,3,-1,-1,-1,-1,-1,3,-1,-1] 0 [0,1,2,3,5,7,11,12], .E [-1,-1,-1,-1,3,-1,-1,-1,-1,3,-1,-1] 0 [0,1,2,3,4,6,11,12], .E [-1,-1,-1,-1,-1,3,-1,-1,-1,3,-1,-1] 0 [0,1,2,3,4,5,11,12], .E [-1,-1,-1,-1,-1,-1,3,-1,-1,3,-1,-1] 0 [0,1,2,3,4,5,11,12], .E [-1,-1,-1,-1,-1,-1,-1,3,-1,3,-1,-1] 0 [0,1,2,3,4,5,11,12], .E [-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1,-1] 0 [0,1,2,3,4,5,11,12], .D [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1] 1031956070400000 1051786006158429388800000000000 1001810746210111437699809280000 [-7644119040000,-7644119040000,-7644119040000,-7644119040000,-7644119040000,-7644119040000,-7644119040000,-7644119040000,-7644119040000,-7644119040000,9555148800000,-9555148800000], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1] 0 [0,1,2,3,4,5,6,13], .E [-1,3,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1] 0 [0,1,3,4,5,6,11,13], .E [-1,-1,3,-1,-1,-1,-1,-1,-1,-1,-1,3,-1] 0 [0,1,2,4,5,6,10,13], .E [-1,-1,-1,3,-1,-1,-1,-1,-1,-1,-1,3,-1] 0 [0,1,2,3,5,6,9,13], .E [-1,-1,-1,-1,3,-1,-1,-1,-1,-1,-1,3,-1] 0 [0,1,2,3,4,6,8,13], .E [-1,-1,-1,-1,-1,3,-1,-1,-1,-1,-1,3,-1] 0 [0,1,2,3,4,5,7,13], .E [-1,-1,-1,-1,-1,-1,3,-1,-1,-1,-1,3,-1] 0 [0,1,2,3,4,5,6,13], .E [-1,-1,-1,-1,-1,-1,-1,3,-1,-1,-1,3,-1] 0 [0,1,2,3,4,5,6,13], .E [-1,-1,-1,-1,-1,-1,-1,-1,3,-1,-1,3,-1] 0 [0,1,2,3,4,5,6,13], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,3,-1] 0 [0,1,2,3,4,5,6,13], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1] 0 [0,1,2,3,4,5,6,13], .D [-1,-1,-1,-1,-1,3,3,-1,-1,-1,-1,-1,-1] 13759414272000000 188109823629422779328102400000000 180325934317820058785965670400000 [-91729428480000,-91729428480000,-91729428480000,-91729428480000,-91729428480000,114661785600000,114661785600000,-91729428480000,-91729428480000,-91729428480000,-91729428480000,-91729428480000,-114661785600000], .P]
def c15_8 : List Instr := [.E [-1,-1,-1,-1,3,-1,-1,3,-1,-1,-1,-1,-1] 0 [0,1,2,3,4,6,5,8,7,9,10,11,12,13], .E [-1,-1,-1,3,-1,-1,-1,-1,3,-1,-1,-1,-1] 0 [0,1,2,3,5,6,4,9,7,8,10,11,12,13], .E [-1,-1,3,-1,-1,-1,-1,-1,-1,3,-1,-1,-1] 0 [0,1,2,4,5,6,3,10,7,8,9,11,12,13], .E [-1,3,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,-1] 0 [0,1,3,4,5,6,2,11,7,8,9,10,12,13], .E [3,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1] 0 [0,2,3,4,5,6,1,12,7,8,9,10,11,13], .D [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3] 13759414272000000 187428266297432117084160000000000 180325934317820058785965670400000 [-114661785600000,-114661785600000,-114661785600000,-114661785600000,-114661785600000,-114661785600000,-114661785600000,-114661785600000,-114661785600000,-114661785600000,-114661785600000,-114661785600000,114661785600000], .P, .F 13453649510400000 13403495771048867, .D [3,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3] 13453649510400000 180325934317820058785965670400000 180325934317820058785965670400000 [191102976000000,-84085309440000,-84085309440000,-84085309440000,-84085309440000,-84085309440000,-84085309440000,-84085309440000,-84085309440000,-84085309440000,-84085309440000,-152882380800000,152882380800000], .P, .E [-1,3,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3] 0 [0,2,1,3,4,5,6,7,8,9,10,12,11,13], .E [-1,-1,3,-1,-1,-1,-1,-1,-1,-1,-1,-1,3] 0 [0,3,1,2,4,5,6,7,8,9,11,12,10,13], .E [-1,-1,-1,3,-1,-1,-1,-1,-1,-1,-1,-1,3] 0 [0,4,1,2,3,5,6,7,8,10,11,12,9,13], .E [-1,-1,-1,-1,3,-1,-1,-1,-1,-1,-1,-1,3] 0 [0,5,1,2,3,4,6,7,9,10,11,12,8,13], .E [-1,-1,-1,-1,-1,3,-1,-1,-1,-1,-1,-1,3] 0 [0,6,1,2,3,4,5,8,9,10,11,12,7,13], .E [-1,-1,-1,-1,-1,-1,3,-1,-1,-1,-1,-1,3] 0 [0,7,1,2,3,4,5,8,9,10,11,12,6,13], .E [-1,-1,-1,-1,-1,-1,-1,3,-1,-1,-1,-1,3] 0 [0,8,1,2,3,4,6,7,9,10,11,12,5,13], .E [-1,-1,-1,-1,-1,-1,-1,-1,3,-1,-1,-1,3] 0 [0,9,1,2,3,5,6,7,8,10,11,12,4,13], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,-1,3] 0 [0,10,1,2,4,5,6,7,8,9,11,12,3,13], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,3] 0 [0,11,1,3,4,5,6,7,8,9,10,12,2,13], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] 0 [0,12,2,3,4,5,6,7,8,9,10,11,1,13], .D [-1,-1,-1,-1,-1,3,3,-1,-1,-1,-1,-1,3] 13453649510400000 180325934317820058785965670400000 180325934317820058785965670400000 [-53508833280000,-53508833280000,-53508833280000,-53508833280000,-53508833280000,152882380800000,152882380800000,-53508833280000,-53508833280000,-53508833280000,-53508833280000,-53508833280000,191102976000000], .P, .E [-1,-1,-1,-1,3,-1,-1,3,-1,-1,-1,-1,3] 0 [0,1,2,3,4,6,5,8,7,9,10,11,12,13], .E [-1,-1,-1,3,-1,-1,-1,-1,3,-1,-1,-1,3] 0 [0,1,2,3,5,6,4,9,7,8,10,11,12,13], .E [-1,-1,3,-1,-1,-1,-1,-1,-1,3,-1,-1,3] 0 [0,1,2,4,5,6,3,10,7,8,9,11,12,13], .E [-1,3,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,3] 0 [0,1,3,4,5,6,2,11,7,8,9,10,12,13], .E [3,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] 0 [0,2,3,4,5,6,1,12,7,8,9,10,11,13], .P, .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3] 0 [0,1,2,3,4,5,6,7,8,9,10,12,11], .D [-1,-1,-1,-1,3,3,-1,-1,-1,-1,-1,-1] 1027369598976000 1050103148548575901777920000000 998956584539997160099524923077 [-6115295232000,-6115295232000,-6115295232000,-6115295232000,9172942848000,9172942848000,-6115295232000,-6115295232000,-6115295232000,-6115295232000,-7644119040000,-7644119040000], .E [-1,-1,-1,-1,-1,3,3,-1,-1,-1,-1,-1,-1] 5 [0,1,2,3,4,5,12,13], .E [-1,-1,-1,-1,-1,3,-1,-1,-1,-1,-1,3,-1] 0 [0,1,2,3,4,5,8,9,10,11,7,12,13], .E [-1,-1,-1,-1,-1,-1,3,-1,-1,-1,-1,3,-1] 0 [0,1,2,3,4,5,8,9,10,11,6,12,13], .E [-1,-1,-1,-1,-1,3,-1,-1,-1,-1,-1,-1,3] 0 [0,1,2,3,4,5,8,9,10,11,7,13,12], .E [-1,-1,-1,-1,-1,-1,3,-1,-1,-1,-1,-1,3] 0 [0,1,2,3,4,5,8,9,10,11,6,13,12], .D [-1,-1,-1,-1,3,-1,-1,3,-1,-1,-1,-1,-1] 13737399209164800 187599473499228171439838330880000 179524485720851969635805822976000 [-73383542784000,-88060251340800,-88060251340800,-88060251340800,117413668454400,-73383542784000,-73383542784000,117413668454400,-88060251340800,-88060251340800,-88060251340800,-110075314176000,-110075314176000], .P, .E [-1,-1,-1,3,-1,-1,-1,-1,3,-1,-1,-1,-1] 0 [0,1,2,3,5,4,6,7,9,8,10,11,12,13], .E [-1,-1,3,-1,-1,-1,-1,-1,-1,3,-1,-1,-1] 0 [0,1,2,4,5,3,6,7,10,8,9,11,12,13], .E [-1,3,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,-1] 0 [0,1,3,4,5,2,6,7,11,8,9,10,12,13], .F 13649338957824000 13152613930650900, .D [3,-1,-1,-1,-1,3,3,-1,-1,-1,-1,-1,-1] 13649338957824000 185765939550418842603749376000000 179524485720851969635805822976000 [110075314176000,-73383542784000,-73383542784000,-73383542784000,-73383542784000,110075314176000,110075314176000,-73383542784000,-73383542784000,-73383542784000,-73383542784000,-91729428480000,-91729428480000], .P, .D [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] 13649338957824000 184559667215675863106322432000000 179524485720851969635805822976000 [-61152952320000,-73383542784000,-73383542784000,-73383542784000,-73383542784000,-61152952320000,-61152952320000,-73383542784000,-73383542784000,-73383542784000,-73383542784000,165112971264000,165112971264000], .P, .F 13426742211379200 13370666010754604, .D [-1,3,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1] 13426742211379200 179900440322731104797510860800000 179524485720851969635805822976000 [-67268247552000,193243329331200,-80721897062400,-80721897062400,-80721897062400,-67268247552000,-67268247552000,-80721897062400,-80721897062400,-80721897062400,-149213203660800,155940028416000,-100902371328000], .P, .E [-1,-1,3,-1,-1,-1,-1,-1,-1,-1,-1,3,-1] 0 [0,1,3,2,4,5,6,7,8,9,11,10,12,13], .E [-1,-1,-1,3,-1,-1,-1,-1,-1,-1,-1,3,-1] 0 [0,1,4,2,3,5,6,7,8,10,11,9,12,13], .E [-1,-1,-1,-1,3,-1,-1,-1,-1,-1,-1,3,-1] 0 [0,1,5,2,3,4,6,7,9,10,11,8,12,13], .E [-1,-1,-1,-1,-1,-1,-1,3,-1,-1,-1,3,-1] 0 [0,1,8,2,3,4,6,7,9,10,11,5,12,13], .E [-1,-1,-1,-1,-1,-1,-1,-1,3,-1,-1,3,-1] 0 [0,1,9,2,3,5,6,7,8,10,11,4,12,13], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,3,-1] 0 [0,1,10,2,4,5,6,7,8,9,11,3,12,13], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1] 0 [0,1,11,3,4,5,6,7,8,9,10,2,12,13], .E [-1,3,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3] 0 [0,1,2,3,4,5,6,7,8,9,10,11,13,12], .E [-1,-1,3,-1,-1,-1,-1,-1,-1,-1,-1,-1,3] 0 [0,1,3,2,4,5,6,7,8,9,11,10,13,12], .E [-1,-1,-1,3,-1,-1,-1,-1,-1,-1,-1,-1,3] 0 [0,1,4,2,3,5,6,7,8,10,11,9,13,12], .E [-1,-1,-1,-1,3,-1,-1,-1,-1,-1,-1,-1,3] 0 [0,1,5,2,3,4,6,7,9,10,11,8,13,12], .E [-1,-1,-1,-1,-1,-1,-1,3,-1,-1,-1,-1,3] 0 [0,1,8,2,3,4,6,7,9,10,11,5,13,12], .E [-1,-1,-1,-1,-1,-1,-1,-1,3,-1,-1,-1,3] 0 [0,1,9,2,3,5,6,7,8,10,11,4,13,12], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,-1,3] 0 [0,1,10,2,4,5,6,7,8,9,11,3,13,12], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,3] 0 [0,1,11,3,4,5,6,7,8,9,10,2,13,12], .D [-1,-1,-1,-1,3,-1,-1,3,-1,-1,-1,3,-1] 13407173266636800 179622997685740219513102663680000 179524485720851969635805822976000 [-42807066624000,-51368479948800,-51368479948800,-51368479948800,154105439846400,-42807066624000,-42807066624000,154105439846400,-51368479948800,-51368479948800,-51368479948800,192631799808000,-64210599936000], .P, .E [-1,-1,-1,3,-1,-1,-1,-1,3,-1,-1,3,-1] 0 [0,1,2,3,5,4,6,7,9,8,10,11,12,13], .E [-1,-1,3,-1,-1,-1,-1,-1,-1,3,-1,3,-1] 0 [0,1,2,4,5,3,6,7,10,8,9,11,12,13], .E [-1,3,-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1] 0 [0,1,3,4,5,2,6,7,11,8,9,10,12,13], .E [-1,-1,-1,-1,3,-1,-1,3,-1,-1,-1,-1,3] 0 [0,1,2,3,4,5,6,7,8,9,10,11,13,12], .E [-1,-1,-1,3,-1,-1,-1,-1,3,-1,-1,-1,3] 0 [0,1,2,3,5,4,6,7,9,8,10,11,13,12], .E [-1,-1,3,-1,-1,-1,-1,-1,-1,3,-1,-1,3] 0 [0,1,2,4,5,3,6,7,10,8,9,11,13,12], .E [-1,3,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,3] 0 [0,1,3,4,5,2,6,7,11,8,9,10,13,12], .P, .E [-1,-1,-1,3,-1,-1,3,-1,-1,-1,-1,-1] 0 [0,1,2,3,5,4,7,6,8,9,10,11,12], .E [-1,-1,3,-1,-1,-1,-1,3,-1,-1,-1,-1] 0 [0,1,2,4,5,3,8,6,7,9,10,11,12], .E [-1,3,-1,-1,-1,-1,-1,-1,3,-1,-1,-1] 0 [0,1,3,4,5,2,9,6,7,8,10,11,12], .E [3,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,-1] 0 [0,2,3,4,5,1,10,6,7,8,9,11,12], .F 1019215872000000 982923023210251, .D [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] 1019215872000000 1028412983799353180160000000000 1011930046676880240100817454546 [-5096079360000,-5096079360000,-5096079360000,-5096079360000,-5096079360000,-5096079360000,-5096079360000,-5096079360000,-5096079360000,-5096079360000,12740198400000,12740198400000], .D [3,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] 13453649510400000 179504811717705282355200000000000 178099688215130922257743872000000 [101921587200000,-61152952320000,-61152952320000,-61152952320000,-61152952320000,-61152952320000,-61152952320000,-61152952320000,-61152952320000,-61152952320000,-61152952320000,152882380800000,152882380800000], .P, .P, .F 1003418025984000 1014117008873962, .P, .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1] 0 [0,1,2,3,4,5,6,7,8,10,9,11], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3] 0 [0,1,2,3,4,5,6,7,8,11,9,10], .F 75829660876800 70593748409965, .D [-1,-1,-1,3,3,-1,-1,-1,-1,-1,-1] 75829660876800 5726203493794798507130880000 5397942528627107976943745066 [-407686348800,-407686348800,-407686348800,713451110400,713451110400,-407686348800,-407686348800,-407686348800,-509607936000,-509607936000,-509607936000], .E [-1,-1,-1,-1,3,3,-1,-1,-1,-1,-1,-1] 14 [0,1,2,3,4,10,11,12], .E [-1,-1,-1,-1,3,-1,-1,-1,-1,3,-1,-1] 0 [0,1,2,3,4,7,8,9,6,10,11,12], .E [-1,-1,-1,-1,-1,3,-1,-1,-1,3,-1,-1] 0 [0,1,2,3,4,7,8,9,5,10,11,12], .E [-1,-1,-1,-1,3,-1,-1,-1,-1,-1,3,-1] 0 [0,1,2,3,4,7,8,9,6,11,10,12], .E [-1,-1,-1,-1,-1,3,-1,-1,-1,-1,3,-1] 0 [0,1,2,3,4,7,8,9,5,11,10,12], .E [-1,-1,-1,-1,3,-1,-1,-1,-1,-1,-1,3] 0 [0,1,2,3,4,7,8,9,6,12,10,11], .E [-1,-1,-1,-1,-1,3,-1,-1,-1,-1,-1,3] 0 [0,1,2,3,4,7,8,9,5,12,10,11], .D [-1,-1,-1,3,-1,-1,3,-1,-1,-1,-1,-1] 1021498915553280 1038497085442155949041962188800 988343331514831475985874944000 [-4892236185600,-5870683422720,-5870683422720,9295248752640,-4892236185600,-4892236185600,9295248752640,-5870683422720,-5870683422720,-7338354278400,-7338354278400,-7338354278400], .E [-1,-1,-1,-1,3,-1,-1,3,-1,-1,-1,-1,-1] 14 [0,1,2,3,4,11,12,13], .E [-1,-1,-1,-1,3,-1,-1,-1,-1,-1,3,-1,-1] 0 [0,1,2,3,4,9,10,6,8,11,12,13], .E [-1,-1,-1,-1,-1,-1,-1,3,-1,-1,3,-1,-1] 0 [0,1,2,3,4,9,10,6,5,11,12,13]]
def c15_9 : List Instr := [.E [-1,-1,-1,-1,3,-1,-1,-1,-1,-1,-1,3,-1] 0 [0,1,2,3,4,9,10,6,8,12,11,13], .E [-1,-1,-1,-1,-1,-1,-1,3,-1,-1,-1,3,-1] 0 [0,1,2,3,4,9,10,6,5,12,11,13], .E [-1,-1,-1,-1,3,-1,-1,-1,-1,-1,-1,-1,3] 0 [0,1,2,3,4,9,10,6,8,13,11,12], .E [-1,-1,-1,-1,-1,-1,-1,3,-1,-1,-1,-1,3] 0 [0,1,2,3,4,9,10,6,5,13,11,12], .D [-1,-1,-1,3,-1,-1,-1,-1,3,-1,-1,-1,-1] 13695130288521216 186527476507804010460182111846400 178498631516732815523601218273280 [-70448201072640,-70448201072640,-84537841287168,119761941823488,-70448201072640,-70448201072640,-70448201072640,-70448201072640,119761941823488,-84537841287168,-105672301608960,-105672301608960,-105672301608960], .P, .E [-1,-1,3,-1,-1,-1,-1,-1,-1,3,-1,-1,-1] 0 [0,1,2,4,3,5,6,7,8,10,9,11,12,13], .F 13596502807019520 13128275266826601, .D [-1,3,-1,-1,-1,3,3,-1,-1,-1,-1,-1,-1] 13596502807019520 184368593677852575153930004070400 178498631516732815523601218273280 [-58706834227200,111542985031680,-70448201072640,-70448201072640,-58706834227200,111542985031680,111542985031680,-58706834227200,-70448201072640,-70448201072640,-88060251340800,-88060251340800,-88060251340800], .P, .E [3,-1,-1,-1,3,-1,-1,3,-1,-1,-1,-1,-1] 0 [0,2,1,3,4,6,5,8,7,9,10,11,12,13], .D [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1] 13596502807019520 183073263979881713970178739404800 178498631516732815523601218273280 [-58706834227200,-58706834227200,-70448201072640,-70448201072640,-58706834227200,-58706834227200,-58706834227200,-58706834227200,-70448201072640,-70448201072640,167314477547520,167314477547520,-88060251340800], .P, .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,3] 0 [0,1,2,3,4,5,6,7,8,9,10,11,13,12], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] 0 [0,1,2,3,4,5,6,7,8,9,10,12,13,11], .F 13380461657063424 13340244611254128, .D [-1,-1,3,-1,-1,-1,-1,-1,-1,-1,3,-1,-1] 13380461657063424 178700326869880084455403636654080 178498631516732815523601218273280 [-64577517649920,-64577517649920,194906689634304,-77493021179904,-64577517649920,-64577517649920,-64577517649920,-64577517649920,-77493021179904,-145592948883456,158508452413440,-96866276474880,-96866276474880], .P, .E [-1,-1,-1,3,-1,-1,-1,-1,-1,-1,3,-1,-1] 0 [0,1,2,4,3,5,6,7,8,10,9,11,12,13], .E [-1,-1,-1,-1,-1,-1,-1,-1,3,-1,3,-1,-1] 0 [0,1,2,9,3,5,6,7,8,10,4,11,12,13], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1,-1] 0 [0,1,2,10,4,5,6,7,8,9,3,11,12,13], .E [-1,-1,3,-1,-1,-1,-1,-1,-1,-1,-1,3,-1] 0 [0,1,2,3,4,5,6,7,8,9,10,12,11,13], .E [-1,-1,-1,3,-1,-1,-1,-1,-1,-1,-1,3,-1] 0 [0,1,2,4,3,5,6,7,8,10,9,12,11,13], .E [-1,-1,-1,-1,-1,-1,-1,-1,3,-1,-1,3,-1] 0 [0,1,2,9,3,5,6,7,8,10,4,12,11,13], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,3,-1] 0 [0,1,2,10,4,5,6,7,8,9,3,12,11,13], .E [-1,-1,3,-1,-1,-1,-1,-1,-1,-1,-1,-1,3] 0 [0,1,2,3,4,5,6,7,8,9,10,13,11,12], .E [-1,-1,-1,3,-1,-1,-1,-1,-1,-1,-1,-1,3] 0 [0,1,2,4,3,5,6,7,8,10,9,13,11,12], .E [-1,-1,-1,-1,-1,-1,-1,-1,3,-1,-1,-1,3] 0 [0,1,2,9,3,5,6,7,8,10,4,13,11,12], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,-1,3] 0 [0,1,2,10,4,5,6,7,8,9,3,13,11,12], .F 13342889283158016 13377809538001764, .P, .E [-1,-1,3,-1,-1,-1,-1,3,-1,-1,-1,-1] 0 [0,1,2,4,3,5,6,8,7,9,10,11,12], .E [-1,3,-1,-1,-1,-1,-1,-1,3,-1,-1,-1] 0 [0,1,3,4,2,5,6,9,7,8,10,11,12], .F 1012692890419200 979759958412151, .D [3,-1,-1,-1,3,3,-1,-1,-1,-1,-1,-1] 1012692890419200 1023153492816024415386992640000 994516924678603447246940472770 [8561413324800,-4892236185600,-4892236185600,-4892236185600,8561413324800,8561413324800,-4892236185600,-4892236185600,-4892236185600,-6115295232000,-6115295232000,-6115295232000], .D [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1] 13492787399884800 180258444719220896212640071680000 176959850210554084355294311219200 [-48922361856000,-48922361856000,-68491306598400,-68491306598400,-68491306598400,-48922361856000,-48922361856000,-68491306598400,-68491306598400,-68491306598400,167559089356800,167559089356800,-85614133248000], .P, .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,3] 0 [0,1,2,3,4,5,6,7,8,9,10,11,13,12], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] 0 [0,1,2,3,4,5,6,7,8,9,10,12,13,11], .D [3,3,-1,-1,-1,3,3,-1,-1,-1,-1,-1,-1] 13385158203801600 177642556999021120673934213120000 176959850210554084355294311219200 [102736959897600,102736959897600,-58706834227200,-58706834227200,-58706834227200,102736959897600,102736959897600,-58706834227200,-58706834227200,-58706834227200,-73383542784000,-73383542784000,-73383542784000], .P, .F 13281442796666880 13323842365602332, .P, .D [-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1] 1012692890419200 1014992007376592748549242880000 1002513771295171165024510900548 [-4076863488000,-4892236185600,-4892236185600,-4892236185600,-4076863488000,-4076863488000,-4892236185600,-4892236185600,-4892236185600,12842119987200,12842119987200,-6115295232000], .D [3,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1] 13385158203801600 177642556999021120673934213120000 176959850210554084355294311219200 [102736959897600,-48922361856000,-58706834227200,-58706834227200,-58706834227200,-48922361856000,-48922361856000,-58706834227200,-58706834227200,-58706834227200,154105439846400,154105439846400,-73383542784000], .P, .F 13319113015296000 13286158771032951, .D [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,3] 13319113015296000 176959850210554084355294311219200 176959850210554084355294311219200 [-124752022732800,-61152952320000,-73383542784000,-73383542784000,-73383542784000,-61152952320000,-61152952320000,-73383542784000,-73383542784000,-73383542784000,192631799808000,-60541422796800,161443794124800], .P, .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] 0 [0,1,2,3,4,5,6,7,8,9,10,12,11,13], .P, .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,3] 0 [0,1,2,3,4,5,6,7,8,9,10,12,11], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] 0 [0,1,2,3,4,5,6,7,8,9,11,12,10], .F 997363883704320 1010108285064137, .P, .E [-1,-1,3,-1,-1,3,-1,-1,-1,-1,-1] 0 [0,1,2,4,3,6,5,7,8,9,10,11], .E [-1,3,-1,-1,-1,-1,3,-1,-1,-1,-1] 0 [0,1,3,4,2,7,5,6,8,9,10,11], .E [3,-1,-1,-1,-1,-1,-1,3,-1,-1,-1] 0 [0,2,3,4,1,8,5,6,7,9,10,11], .F 75082235904000 72723034541181, .D [-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1] 75082235904000 5576283734378715021312000000 5576283734378715021312000001 [-339738624000,-339738624000,-339738624000,-339738624000,-339738624000,-339738624000,-339738624000,-339738624000,976748544000,976748544000,-424673280000], .P, .E [-1,-1,-1,-1,-1,-1,-1,-1,3,-1,3] 0 [0,1,2,3,4,5,6,7,8,9,11,10], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] 0 [0,1,2,3,4,5,6,7,8,10,11,9], .F 73995072307200 75975783486090, .P, .E [-1,-1,-1,-1,-1,-1,-1,3,-1,-1] 0 [0,1,2,3,4,5,6,8,7,9,10], .E [-1,-1,-1,-1,-1,-1,-1,-1,3,-1] 0 [0,1,2,3,4,5,6,9,7,8,10], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,3] 0 [0,1,2,3,4,5,6,10,7,8,9], .F 5544534343680 5107887782601, .D [-1,-1,3,3,-1,-1,-1,-1,-1,-1] 5544534343680 30635487866488368188620800 28616893706856055876266667 [-27179089920,-27179089920,54358179840,54358179840,-27179089920,-27179089920,-33973862400,-33973862400,-33973862400,-33973862400], .E [-1,-1,-1,3,3,-1,-1,-1,-1,-1,-1] 28 [0,1,2,3,8,9,10,11], .E [-1,-1,-1,3,-1,-1,-1,3,-1,-1,-1] 0 [0,1,2,3,6,7,5,8,9,10,11], .E [-1,-1,-1,-1,3,-1,-1,3,-1,-1,-1] 0 [0,1,2,3,6,7,4,8,9,10,11], .E [-1,-1,-1,3,-1,-1,-1,-1,3,-1,-1] 0 [0,1,2,3,6,7,5,9,8,10,11], .E [-1,-1,-1,-1,3,-1,-1,-1,3,-1,-1] 0 [0,1,2,3,6,7,4,9,8,10,11], .E [-1,-1,-1,3,-1,-1,-1,-1,-1,3,-1] 0 [0,1,2,3,6,7,5,10,8,9,11], .E [-1,-1,-1,-1,3,-1,-1,-1,-1,3,-1] 0 [0,1,2,3,6,7,4,10,8,9,11], .E [-1,-1,-1,3,-1,-1,-1,-1,-1,-1,3] 0 [0,1,2,3,6,7,5,11,8,9,10], .E [-1,-1,-1,-1,3,-1,-1,-1,-1,-1,3] 0 [0,1,2,3,6,7,4,11,8,9,10], .D [-1,-1,3,-1,-1,3,-1,-1,-1,-1,-1] 75144747810816 5624675572287264399430778880 5316116893774003934607005014 [-326149079040,-391378894848,717527973888,-326149079040,-326149079040,717527973888,-391378894848,-489223618560,-489223618560,-489223618560,-489223618560], .E [-1,-1,-1,3,-1,-1,3,-1,-1,-1,-1,-1] 28 [0,1,2,3,9,10,11,12], .E [-1,-1,-1,3,-1,-1,-1,-1,3,-1,-1,-1] 0 [0,1,2,3,8,5,7,9,10,11,12], .E [-1,-1,-1,-1,-1,-1,3,-1,3,-1,-1,-1] 0 [0,1,2,3,8,5,4,9,10,11,12], .E [-1,-1,-1,3,-1,-1,-1,-1,-1,3,-1,-1] 0 [0,1,2,3,8,5,7,10,9,11,12], .E [-1,-1,-1,-1,-1,-1,3,-1,-1,3,-1,-1] 0 [0,1,2,3,8,5,4,10,9,11,12], .E [-1,-1,-1,3,-1,-1,-1,-1,-1,-1,3,-1] 0 [0,1,2,3,8,5,7,11,9,10,12], .E [-1,-1,-1,-1,-1,-1,3,-1,-1,-1,3,-1] 0 [0,1,2,3,8,5,4,11,9,10,12], .E [-1,-1,-1,3,-1,-1,-1,-1,-1,-1,-1,3] 0 [0,1,2,3,8,5,7,12,9,10,11], .E [-1,-1,-1,-1,-1,-1,3,-1,-1,-1,-1,3] 0 [0,1,2,3,8,5,4,12,9,10,11], .D [-1,-1,3,-1,-1,-1,-1,3,-1,-1,-1,-1] 1014454095446016 1016411962239204484414785454080 984820035954387947716420514612 [-4696546738176,-4696546738176,9393093476352,-4696546738176,-4696546738176,-4696546738176,-4696546738176,9393093476352,-7044820107264,-7044820107264,-7044820107264,-7044820107264], .E [-1,-1,-1,3,-1,-1,-1,-1,3,-1,-1,-1,-1] 28 [0,1,2,3,10,11,12,13], .E [-1,-1,-1,3,-1,-1,-1,-1,-1,3,-1,-1,-1] 0 [0,1,2,3,6,5,9,10,11,12,13], .E [-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1,-1,-1] 0 [0,1,2,3,6,5,4,10,11,12,13], .E [-1,-1,-1,3,-1,-1,-1,-1,-1,-1,3,-1,-1] 0 [0,1,2,3,6,5,9,11,10,12,13], .E [-1,-1,-1,-1,-1,-1,-1,-1,3,-1,3,-1,-1] 0 [0,1,2,3,6,5,4,11,10,12,13], .E [-1,-1,-1,3,-1,-1,-1,-1,-1,-1,-1,3,-1] 0 [0,1,2,3,6,5,9,12,10,11,13], .E [-1,-1,-1,-1,-1,-1,-1,-1,3,-1,-1,3,-1] 0 [0,1,2,3,6,5,4,12,10,11,13], .E [-1,-1,-1,3,-1,-1,-1,-1,-1,-1,-1,-1,3] 0 [0,1,2,3,6,5,9,13,10,11,12], .E [-1,-1,-1,-1,-1,-1,-1,-1,3,-1,-1,-1,3] 0 [0,1,2,3,6,5,4,13,10,11,12], .D [-1,-1,3,-1,-1,3,3,-1,-1,-1,-1,-1,-1] 13526054605946880 182496767820049165176674728280064 177267606471789830588955692630016 [-56358560858112,-56358560858112,112717121716224,-56358560858112,-56358560858112,112717121716224,112717121716224,-56358560858112,-56358560858112,-84537841287168,-84537841287168,-84537841287168,-84537841287168]]
def c15_10 : List Instr := [.P, .E [-1,3,-1,-1,3,-1,-1,3,-1,-1,-1,-1,-1] 0 [0,1,3,2,4,6,5,8,7,9,10,11,12,13], .E [3,-1,-1,3,-1,-1,-1,-1,3,-1,-1,-1,-1] 0 [0,2,3,1,5,6,4,9,7,8,10,11,12,13], .D [-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1,-1] 13526054605946880 182496767820049165176674728280064 177267606471789830588955692630016 [-56358560858112,-56358560858112,-56358560858112,-56358560858112,-56358560858112,-56358560858112,-56358560858112,-56358560858112,-56358560858112,169075682574336,169075682574336,-84537841287168,-84537841287168], .P, .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,3,-1] 0 [0,1,2,3,4,5,6,7,8,9,10,12,11,13], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1] 0 [0,1,2,3,4,5,6,7,8,9,11,12,10,13], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,-1,3] 0 [0,1,2,3,4,5,6,7,8,9,10,13,11,12], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,3] 0 [0,1,2,3,4,5,6,7,8,9,11,13,10,12], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] 0 [0,1,2,3,4,5,6,7,8,9,12,13,10,11], .P, .F 1005061001969664 976808431369355, .D [-1,3,-1,-1,3,3,-1,-1,-1,-1,-1,-1] 1005061001969664 1007941862553877780377995575296 983900502774225120500999020200 [-3913788948480,8610335686656,-4696546738176,-3913788948480,8610335686656,8610335686656,-3913788948480,-4696546738176,-5870683422720,-5870683422720,-5870683422720,-5870683422720], .D [-1,3,-1,-1,3,-1,-1,3,-1,-1,-1,-1,-1] 13413337484230656 179485294461095299945594393460736 175626239745199184009428325105664 [-46965467381760,112717121716224,-46965467381760,-65751654334464,112717121716224,-46965467381760,-46965467381760,112717121716224,-65751654334464,-82189567918080,-82189567918080,-82189567918080,-82189567918080], .P, .D [-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1,-1] 13413337484230656 179485294461095299945594393460736 175626239745199184009428325105664 [-46965467381760,-54793045278720,-46965467381760,-65751654334464,-54793045278720,-46965467381760,-46965467381760,-54793045278720,-65751654334464,169075682574336,169075682574336,-82189567918080,-82189567918080], .P, .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,3,-1] 0 [0,1,2,3,4,5,6,7,8,9,10,12,11,13], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1] 0 [0,1,2,3,4,5,6,7,8,9,11,12,10,13], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,-1,3] 0 [0,1,2,3,4,5,6,7,8,9,10,13,11,12], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,3] 0 [0,1,2,3,4,5,6,7,8,9,11,13,10,12], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] 0 [0,1,2,3,4,5,6,7,8,9,12,13,10,11], .F 13300620362514432 13204364530256972, .D [3,-1,3,-1,-1,3,3,-1,-1,-1,-1,-1,-1] 13300620362514432 175626239745199184009428325105664 175626239745199184009428325105664 [103324028239872,-46965467381760,103324028239872,-56358560858112,-46965467381760,103324028239872,103324028239872,-46965467381760,-56358560858112,-70448201072640,-70448201072640,-70448201072640,-70448201072640], .P, .F 13208254943330304 13296702743755272, .P, .E [3,-1,-1,3,-1,-1,3,-1,-1,-1,-1,-1] 0 [0,2,1,3,5,4,7,6,8,9,10,11,12], .D [-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1,-1] 1005061001969664 1007941862553877780377995575296 983900502774225120500999020200 [-3913788948480,-3913788948480,-4696546738176,-3913788948480,-3913788948480,-3913788948480,-3913788948480,-4696546738176,12915503529984,12915503529984,-5870683422720,-5870683422720], .D [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] 13413337484230656 178088080933836615725525596372992 175626239745199184009428325105664 [-46965467381760,-54793045278720,-54793045278720,-65751654334464,-54793045278720,-54793045278720,-54793045278720,-54793045278720,-65751654334464,-70448201072640,-70448201072640,169075682574336,169075682574336], .P, .F 13300620362514432 13204364530256972, .D [3,-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1,-1] 13300620362514432 175626239745199184009428325105664 175626239745199184009428325105664 [103324028239872,-46965467381760,-46965467381760,-56358560858112,-46965467381760,-46965467381760,-46965467381760,-46965467381760,-56358560858112,154986042359808,154986042359808,-70448201072640,-70448201072640], .P, .F 13244261801656320 13260553315492108, .P, .E [-1,-1,-1,-1,-1,-1,-1,-1,3,-1,3,-1] 0 [0,1,2,3,4,5,6,7,8,9,11,10,12], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1] 0 [0,1,2,3,4,5,6,7,8,10,11,9,12], .E [-1,-1,-1,-1,-1,-1,-1,-1,3,-1,-1,3] 0 [0,1,2,3,4,5,6,7,8,9,12,10,11], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,3] 0 [0,1,2,3,4,5,6,7,8,10,12,9,11], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] 0 [0,1,2,3,4,5,6,7,8,11,12,9,10], .F 990188603965440 1006371654753347, .P, .E [-1,3,-1,-1,-1,-1,3,-1,-1,-1,-1] 0 [0,1,3,2,4,5,7,6,8,9,10,11], .F 74361990021120 72433455503658, .D [3,-1,-1,3,3,-1,-1,-1,-1,-1,-1] 74361990021120 5519068237725286441313894400 5407078744041033434105611138 [652298158080,-326149079040,-326149079040,652298158080,652298158080,-326149079040,-326149079040,-407686348800,-407686348800,-407686348800,-407686348800], .D [-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1,-1] 995406989230080 988750159061623253831673446400 972776582752183226362516638889 [-3261490790400,-3261490790400,-4566087106560,-4566087106560,-3261490790400,-3261490790400,-4566087106560,-4566087106560,12882888622080,12882888622080,-5707608883200,-5707608883200], .D [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] 13296445654302720 174968747783095104460439735500800 173939279498425463913802975150080 [-45660871065600,-45660871065600,-45660871065600,-63925219491840,-63925219491840,-45660871065600,-45660871065600,-63925219491840,-63925219491840,-68491306598400,-68491306598400,168945222942720,168945222942720], .P, .F 13181641178480640 13195570805127491, .P, .E [-1,-1,-1,-1,-1,-1,-1,-1,3,-1,3,-1] 0 [0,1,2,3,4,5,6,7,8,9,11,10,12], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1] 0 [0,1,2,3,4,5,6,7,8,10,11,9,12], .E [-1,-1,-1,-1,-1,-1,-1,-1,3,-1,-1,3] 0 [0,1,2,3,4,5,6,7,8,9,12,10,11], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,3] 0 [0,1,2,3,4,5,6,7,8,10,12,9,11], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] 0 [0,1,2,3,4,5,6,7,8,11,12,9,10], .F 986274815016960 993351841714679, .P, .D [-1,-1,-1,-1,-1,-1,-1,3,3,-1,-1] 74361990021120 5519068237725286441313894400 5407078744041033434105611138 [-271790899200,-326149079040,-326149079040,-271790899200,-271790899200,-326149079040,-326149079040,978447237120,978447237120,-407686348800,-407686348800], .D [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] 995406989230080 980213069776161828563111116800 980213069776161828563111116801 [-3261490790400,-3805072588800,-4566087106560,-4566087106560,-3805072588800,-3805072588800,-4566087106560,-4566087106560,-4892236185600,-4892236185600,12882888622080,12882888622080], .P, .F 986274815016960 993351841714679, .P, .E [-1,-1,-1,-1,-1,-1,-1,3,-1,3,-1] 0 [0,1,2,3,4,5,6,7,8,10,9,11], .E [-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1] 0 [0,1,2,3,4,5,6,7,9,10,8,11], .E [-1,-1,-1,-1,-1,-1,-1,3,-1,-1,3] 0 [0,1,2,3,4,5,6,7,8,11,9,10], .E [-1,-1,-1,-1,-1,-1,-1,-1,3,-1,3] 0 [0,1,2,3,4,5,6,7,9,11,8,10], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] 0 [0,1,2,3,4,5,6,7,10,11,8,9], .F 73307441332224 75604566960987, .P, .E [-1,3,-1,-1,3,-1,-1,-1,-1,-1] 0 [0,1,3,2,5,4,6,7,8,9,10], .E [3,-1,-1,-1,-1,3,-1,-1,-1,-1] 0 [0,2,3,1,6,4,5,7,8,9,10], .F 5481116467200 5348420410314, .D [-1,-1,-1,-1,-1,-1,3,3,-1,-1] 5481116467200 29991338912505491619840000 29466000151023891227198694 [-22649241600,-22649241600,-22649241600,-22649241600,-22649241600,-22649241600,73610035200,73610035200,-28311552000,-28311552000], .D [-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] 73564736716800 5351065523078853380014080000 5351065523078853380014080001 [-226492416000,-317089382400,-317089382400,-317089382400,-317089382400,-317089382400,-317089382400,-339738624000,-339738624000,973917388800,973917388800], .P, .F 72839960985600 74455186992308, .P, .E [-1,-1,-1,-1,-1,-1,3,-1,3,-1] 0 [0,1,2,3,4,5,6,7,9,8,10], .E [-1,-1,-1,-1,-1,-1,-1,3,3,-1] 0 [0,1,2,3,4,5,6,8,9,7,10], .E [-1,-1,-1,-1,-1,-1,3,-1,-1,3] 0 [0,1,2,3,4,5,6,7,10,8,9], .E [-1,-1,-1,-1,-1,-1,-1,3,-1,3] 0 [0,1,2,3,4,5,6,8,10,7,9], .E [-1,-1,-1,-1,-1,-1,-1,-1,3,3] 0 [0,1,2,3,4,5,6,9,10,7,8], .F 5406373969920 5650375697905, .P, .E [-1,-1,-1,-1,-1,3,-1,-1,-1] 0 [0,1,2,3,4,6,5,7,8,9], .E [-1,-1,-1,-1,-1,-1,3,-1,-1] 0 [0,1,2,3,4,7,5,6,8,9], .E [-1,-1,-1,-1,-1,-1,-1,3,-1] 0 [0,1,2,3,4,8,5,6,7,9], .E [-1,-1,-1,-1,-1,-1,-1,-1,3] 0 [0,1,2,3,4,9,5,6,7,8], .F 402250530816 367196840148, .D [-1,3,3,-1,-1,-1,-1,-1,-1] 402250530816 161332719667270920437760 149444091147784610186223 [-1811939328,4076863488,4076863488,-1811939328,-2264924160,-2264924160,-2264924160,-2264924160,-2264924160], .E [-1,-1,3,3,-1,-1,-1,-1,-1,-1] 48 [0,1,2,6,7,8,9,10], .E [-1,3,3,3,-1,-1,-1,-1,-1,-1] 48 [0,1,5,6,7,8,9,10], .E [-1,-1,3,3,3,-1,-1,-1,-1,-1] 48 [0,1,2,6,7,8,9,10], .E [-1,-1,3,-1,-1,3,-1,-1,-1,-1] 0 [0,1,2,5,4,6,7,8,9,10], .E [-1,-1,-1,3,-1,3,-1,-1,-1,-1] 0 [0,1,2,5,3,6,7,8,9,10], .E [-1,-1,3,-1,-1,-1,3,-1,-1,-1] 0 [0,1,2,5,4,7,6,8,9,10], .E [-1,-1,-1,3,-1,-1,3,-1,-1,-1] 0 [0,1,2,5,3,7,6,8,9,10], .E [-1,-1,3,-1,-1,-1,-1,3,-1,-1] 0 [0,1,2,5,4,8,6,7,9,10], .E [-1,-1,-1,3,-1,-1,-1,3,-1,-1] 0 [0,1,2,5,3,8,6,7,9,10]]
def c15_11 : List Instr := [.E [-1,-1,3,-1,-1,-1,-1,-1,3,-1] 0 [0,1,2,5,4,9,6,7,8,10], .E [-1,-1,-1,3,-1,-1,-1,-1,3,-1] 0 [0,1,2,5,3,9,6,7,8,10], .E [-1,-1,3,-1,-1,-1,-1,-1,-1,3] 0 [0,1,2,5,4,10,6,7,8,9], .E [-1,-1,-1,3,-1,-1,-1,-1,-1,3] 0 [0,1,2,5,3,10,6,7,8,9], .D [-1,3,-1,-1,3,-1,-1,-1,-1,-1] 5479304527872 29597285222124040155561984 29027134554491477923941420 [-21743271936,54358179840,-21743271936,-21743271936,54358179840,-32614907904,-32614907904,-32614907904,-32614907904,-32614907904], .E [-1,-1,3,-1,-1,3,-1,-1,-1,-1,-1] 48 [0,1,2,7,8,9,10,11], .D [-1,3,-1,3,3,-1,-1,-1,-1,-1,-1] 73579232231424 5404100059648548148472709120 5328893443619544818012867228 [-260919263232,652298158080,-260919263232,652298158080,652298158080,-260919263232,-391378894848,-391378894848,-391378894848,-391378894848,-391378894848], .D [-1,3,-1,3,-1,-1,3,-1,-1,-1,-1,-1] 986274815016960 970816552937752516272297345024 961099287580071294490692777964 [-3131031158784,8610335686656,-3131031158784,8610335686656,-3131031158784,-3131031158784,8610335686656,-5479304527872,-5479304527872,-5479304527872,-5479304527872,-5479304527872], .D [-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1,-1,-1] 13194165303115776 173709392317342931684506761953280 172343506292017890850373590056960 [-43834436222976,-43834436222976,-43834436222976,-43834436222976,-43834436222976,-43834436222976,-43834436222976,-43834436222976,169858440364032,169858440364032,-76710263390208,-76710263390208,-76710263390208], .P, .E [-1,-1,-1,-1,-1,-1,-1,-1,3,-1,3,-1,-1] 0 [0,1,2,3,4,5,6,7,8,9,11,10,12,13], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1,-1] 0 [0,1,2,3,4,5,6,7,8,10,11,9,12,13], .E [-1,-1,-1,-1,-1,-1,-1,-1,3,-1,-1,3,-1] 0 [0,1,2,3,4,5,6,7,8,9,12,10,11,13], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,3,-1] 0 [0,1,2,3,4,5,6,7,8,10,12,9,11,13], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1] 0 [0,1,2,3,4,5,6,7,8,11,12,9,10,13], .E [-1,-1,-1,-1,-1,-1,-1,-1,3,-1,-1,-1,3] 0 [0,1,2,3,4,5,6,7,8,9,13,10,11,12], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,-1,3] 0 [0,1,2,3,4,5,6,7,8,10,13,9,11,12], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,3] 0 [0,1,2,3,4,5,6,7,8,11,13,9,10,12], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] 0 [0,1,2,3,4,5,6,7,8,12,13,9,10,11], .F 13075186119081984 13180960081363509, .P, .D [-1,-1,-1,-1,-1,-1,-1,3,3,-1,-1,-1] 986274815016960 970816552937752516272297345024 961099287580071294490692777964 [-3131031158784,-3652869685248,-3131031158784,-3652869685248,-3131031158784,-3131031158784,-3652869685248,12915503529984,12915503529984,-5479304527872,-5479304527872,-5479304527872], .D [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1] 13194165303115776 172343506292017890850373590056960 172343506292017890850373590056960 [-43834436222976,-43834436222976,-51140175593472,-43834436222976,-51140175593472,-43834436222976,-43834436222976,-51140175593472,-65751654334464,-65751654334464,169858440364032,169858440364032,-76710263390208], .P, .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,3] 0 [0,1,2,3,4,5,6,7,8,9,10,11,13,12], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] 0 [0,1,2,3,4,5,6,7,8,9,10,12,13,11], .F 13075186119081984 13180960081363509, .P, .E [-1,-1,-1,-1,-1,-1,-1,3,-1,3,-1,-1] 0 [0,1,2,3,4,5,6,7,8,10,9,11,12], .E [-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1,-1] 0 [0,1,2,3,4,5,6,7,9,10,8,11,12], .E [-1,-1,-1,-1,-1,-1,-1,3,-1,-1,3,-1] 0 [0,1,2,3,4,5,6,7,8,11,9,10,12], .E [-1,-1,-1,-1,-1,-1,-1,-1,3,-1,3,-1] 0 [0,1,2,3,4,5,6,7,9,11,8,10,12], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1] 0 [0,1,2,3,4,5,6,7,10,11,8,9,12], .E [-1,-1,-1,-1,-1,-1,-1,3,-1,-1,-1,3] 0 [0,1,2,3,4,5,6,7,8,12,9,10,11], .E [-1,-1,-1,-1,-1,-1,-1,-1,3,-1,-1,3] 0 [0,1,2,3,4,5,6,7,9,12,8,10,11], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,3] 0 [0,1,2,3,4,5,6,7,10,12,8,9,11], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] 0 [0,1,2,3,4,5,6,7,11,12,8,9,10], .F 976881721540608 991342025655382, .P, .E [3,-1,3,-1,-1,3,-1,-1,-1,-1,-1] 0 [0,2,1,4,3,6,5,7,8,9,10,11], .D [-1,-1,-1,-1,-1,-1,3,3,-1,-1,-1] 73579232231424 5404100059648548148472709120 5328893443619544818012867228 [-260919263232,-260919263232,-260919263232,-260919263232,-260919263232,-260919263232,978447237120,978447237120,-391378894848,-391378894848,-391378894848], .D [-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1] 986274815016960 962062155925024800178717065216 962062155925024800178717065217 [-3131031158784,-3652869685248,-3652869685248,-3652869685248,-3652869685248,-3652869685248,-3652869685248,-4696546738176,-4696546738176,12915503529984,12915503529984,-5479304527872], .P, .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,3] 0 [0,1,2,3,4,5,6,7,8,9,10,12,11], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] 0 [0,1,2,3,4,5,6,7,8,9,11,12,10], .F 976881721540608 991342025655382, .P, .E [-1,-1,-1,-1,-1,-1,3,-1,3,-1,-1] 0 [0,1,2,3,4,5,6,7,9,8,10,11], .E [-1,-1,-1,-1,-1,-1,-1,3,3,-1,-1] 0 [0,1,2,3,4,5,6,8,9,7,10,11], .E [-1,-1,-1,-1,-1,-1,3,-1,-1,3,-1] 0 [0,1,2,3,4,5,6,7,10,8,9,11], .E [-1,-1,-1,-1,-1,-1,-1,3,-1,3,-1] 0 [0,1,2,3,4,5,6,8,10,7,9,11], .E [-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1] 0 [0,1,2,3,4,5,6,9,10,7,8,11], .E [-1,-1,-1,-1,-1,-1,3,-1,-1,-1,3] 0 [0,1,2,3,4,5,6,7,11,8,9,10], .E [-1,-1,-1,-1,-1,-1,-1,3,-1,-1,3] 0 [0,1,2,3,4,5,6,8,11,7,9,10], .E [-1,-1,-1,-1,-1,-1,-1,-1,3,-1,3] 0 [0,1,2,3,4,5,6,9,11,7,8,10], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] 0 [0,1,2,3,4,5,6,10,11,7,8,9], .P, .F 5414074712064 5324594095137, .D [3,-1,3,3,-1,-1,-1,-1,-1,-1] 5414074712064 29264928000362599988330496 28967688269599144665560393 [48922361856,-21743271936,48922361856,48922361856,-21743271936,-27179089920,-27179089920,-27179089920,-27179089920,-27179089920], .D [-1,-1,-1,-1,-1,-1,3,3,-1,-1,-1] 72752987897856 5283730958525717832202715136 5257629655652849615975789501 [-217432719360,-217432719360,-304405807104,-217432719360,-217432719360,-304405807104,973011419136,973011419136,-380507258880,-380507258880,-380507258880], .D [-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1] 975925017575424 941843460107669682824436252672 941843460107669682824436252673 [-3044058071040,-3044058071040,-3044058071040,-4261681299456,-3044058071040,-3044058071040,-4261681299456,-4566087106560,-4566087106560,12861145350144,12861145350144,-5327101624320], .P, .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,3] 0 [0,1,2,3,4,5,6,7,8,9,10,12,11], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] 0 [0,1,2,3,4,5,6,7,8,9,11,12,10], .P, .E [-1,-1,-1,-1,-1,-1,3,-1,3,-1,-1] 0 [0,1,2,3,4,5,6,7,9,8,10,11], .E [-1,-1,-1,-1,-1,-1,-1,3,3,-1,-1] 0 [0,1,2,3,4,5,6,8,9,7,10,11], .E [-1,-1,-1,-1,-1,-1,3,-1,-1,3,-1] 0 [0,1,2,3,4,5,6,7,10,8,9,11], .E [-1,-1,-1,-1,-1,-1,-1,3,-1,3,-1] 0 [0,1,2,3,4,5,6,8,10,7,9,11], .E [-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1] 0 [0,1,2,3,4,5,6,9,10,7,8,11], .E [-1,-1,-1,-1,-1,-1,3,-1,-1,-1,3] 0 [0,1,2,3,4,5,6,7,11,8,9,10], .E [-1,-1,-1,-1,-1,-1,-1,3,-1,-1,3] 0 [0,1,2,3,4,5,6,8,11,7,9,10], .E [-1,-1,-1,-1,-1,-1,-1,-1,3,-1,3] 0 [0,1,2,3,4,5,6,9,11,7,8,10], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] 0 [0,1,2,3,4,5,6,10,11,7,8,9], .P, .D [-1,-1,-1,-1,-1,3,3,-1,-1,-1] 5414074712064 29264928000362599988330496 28967688269599144665560393 [-18119393280,-21743271936,-18119393280,-18119393280,-21743271936,73383542784,73383542784,-27179089920,-27179089920,-27179089920], .D [-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1] 72752987897856 5232405169872362227202260992 5232405169872362227202260993 [-217432719360,-253671505920,-304405807104,-253671505920,-253671505920,-304405807104,-326149079040,-326149079040,973011419136,973011419136,-380507258880], .P, .E [-1,-1,-1,-1,-1,-1,-1,-1,3,-1,3] 0 [0,1,2,3,4,5,6,7,8,9,11,10], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] 0 [0,1,2,3,4,5,6,7,8,10,11,9], .P, .E [-1,-1,-1,-1,-1,3,-1,3,-1,-1] 0 [0,1,2,3,4,5,6,8,7,9,10], .E [-1,-1,-1,-1,-1,-1,3,3,-1,-1] 0 [0,1,2,3,4,5,7,8,6,9,10], .E [-1,-1,-1,-1,-1,3,-1,-1,3,-1] 0 [0,1,2,3,4,5,6,9,7,8,10], .E [-1,-1,-1,-1,-1,-1,3,-1,3,-1] 0 [0,1,2,3,4,5,7,9,6,8,10], .E [-1,-1,-1,-1,-1,-1,-1,3,3,-1] 0 [0,1,2,3,4,5,8,9,6,7,10], .E [-1,-1,-1,-1,-1,3,-1,-1,-1,3] 0 [0,1,2,3,4,5,6,10,7,8,9], .E [-1,-1,-1,-1,-1,-1,3,-1,-1,3] 0 [0,1,2,3,4,5,7,10,6,8,9], .E [-1,-1,-1,-1,-1,-1,-1,3,-1,3] 0 [0,1,2,3,4,5,8,10,6,7,9], .E [-1,-1,-1,-1,-1,-1,-1,-1,3,3] 0 [0,1,2,3,4,5,9,10,6,7,8], .F 5341597138944 5619516646234, .P, .E [3,-1,-1,3,-1,-1,-1,-1,-1] 0 [0,2,1,4,3,5,6,7,8,9], .F 397116702720 391553666763, .D [-1,-1,-1,-1,3,3,-1,-1,-1] 397116702720 157473680848069224038400 156394963933418191376663 [-1509949440,-1509949440,-1509949440,-1509949440,5473566720,5473566720,-1887436800,-1887436800,-1887436800], .D [-1,-1,-1,-1,-1,-1,-1,3,3,-1] 5348240916480 28263977871107985034444800 28263977871107985034444801 [-15099494400,-21139292160,-21139292160,-21139292160,-21139292160,-22649241600,-22649241600,72855060480,72855060480,-26424115200], .P, .E [-1,-1,-1,-1,-1,-1,-1,3,-1,3] 0 [0,1,2,3,4,5,6,7,8,10,9], .E [-1,-1,-1,-1,-1,-1,-1,-1,3,3] 0 [0,1,2,3,4,5,6,7,9,10,8], .P]
def c15_12 : List Instr := [.E [-1,-1,-1,-1,3,-1,3,-1,-1] 0 [0,1,2,3,4,5,7,6,8,9], .E [-1,-1,-1,-1,-1,3,3,-1,-1] 0 [0,1,2,3,4,6,7,5,8,9], .E [-1,-1,-1,-1,3,-1,-1,3,-1] 0 [0,1,2,3,4,5,8,6,7,9], .E [-1,-1,-1,-1,-1,3,-1,3,-1] 0 [0,1,2,3,4,6,8,5,7,9], .E [-1,-1,-1,-1,-1,-1,3,3,-1] 0 [0,1,2,3,4,7,8,5,6,9], .E [-1,-1,-1,-1,3,-1,-1,-1,3] 0 [0,1,2,3,4,5,9,6,7,8], .E [-1,-1,-1,-1,-1,3,-1,-1,3] 0 [0,1,2,3,4,6,9,5,7,8], .E [-1,-1,-1,-1,-1,-1,3,-1,3] 0 [0,1,2,3,4,7,9,5,6,8], .E [-1,-1,-1,-1,-1,-1,-1,3,3] 0 [0,1,2,3,4,8,9,5,6,7], .F 391982874624 417875199698, .P, .E [-1,-1,-1,3,-1,-1,-1,-1] 0 [0,1,2,4,3,5,6,7,8], .E [-1,-1,-1,-1,3,-1,-1,-1] 0 [0,1,2,5,3,4,6,7,8], .E [-1,-1,-1,-1,-1,3,-1,-1] 0 [0,1,2,6,3,4,5,7,8], .E [-1,-1,-1,-1,-1,-1,3,-1] 0 [0,1,2,7,3,4,5,6,8], .E [-1,-1,-1,-1,-1,-1,-1,3] 0 [0,1,2,8,3,4,5,6,7], .F 28991029248 26263815740, .D [3,3,-1,-1,-1,-1,-1,-1] 28991029248 827347280344979079168 823793914734113643344 [301989888,301989888,-150994944,-150994944,-150994944,-150994944,-150994944,-150994944], .D [3,3,3,-1,-1,-1,-1,-1,-1] 391378894848 152967319388227243081728 152967319388227243081729 [3623878656,3623878656,3623878656,-1811939328,-1811939328,-1811939328,-1811939328,-1811939328,-1811939328], .P, .D [-1,-1,-1,3,3,-1,-1,-1,-1] 391378894848 152967319388227243081728 152967319388227243081729 [-1207959552,-1207959552,-1207959552,5435817984,5435817984,-1811939328,-1811939328,-1811939328,-1811939328], .P, .E [-1,-1,-1,3,-1,3,-1,-1,-1] 0 [0,1,2,3,4,6,5,7,8,9], .E [-1,-1,-1,-1,3,3,-1,-1,-1] 0 [0,1,2,3,5,6,4,7,8,9], .E [-1,-1,-1,3,-1,-1,3,-1,-1] 0 [0,1,2,3,4,7,5,6,8,9], .E [-1,-1,-1,-1,3,-1,3,-1,-1] 0 [0,1,2,3,5,7,4,6,8,9], .E [-1,-1,-1,-1,-1,3,3,-1,-1] 0 [0,1,2,3,6,7,4,5,8,9], .E [-1,-1,-1,3,-1,-1,-1,3,-1] 0 [0,1,2,3,4,8,5,6,7,9], .E [-1,-1,-1,-1,3,-1,-1,3,-1] 0 [0,1,2,3,5,8,4,6,7,9], .E [-1,-1,-1,-1,-1,3,-1,3,-1] 0 [0,1,2,3,6,8,4,5,7,9], .E [-1,-1,-1,-1,-1,-1,3,3,-1] 0 [0,1,2,3,7,8,4,5,6,9], .E [-1,-1,-1,3,-1,-1,-1,-1,3] 0 [0,1,2,3,4,9,5,6,7,8], .E [-1,-1,-1,-1,3,-1,-1,-1,3] 0 [0,1,2,3,5,9,4,6,7,8], .E [-1,-1,-1,-1,-1,3,-1,-1,3] 0 [0,1,2,3,6,9,4,5,7,8], .E [-1,-1,-1,-1,-1,-1,3,-1,3] 0 [0,1,2,3,7,9,4,5,6,8], .E [-1,-1,-1,-1,-1,-1,-1,3,3] 0 [0,1,2,3,8,9,4,5,6,7], .P, .F 28588376064 28562926946, .D [-1,-1,3,3,-1,-1,-1,-1] 28588376064 816281936060529770496 816281936060529770497 [-100663296,-100663296,402653184,402653184,-125829120,-125829120,-125829120,-125829120], .P, .E [-1,-1,3,-1,3,-1,-1,-1] 0 [0,1,2,3,5,4,6,7,8], .E [-1,-1,-1,3,3,-1,-1,-1] 0 [0,1,2,4,5,3,6,7,8], .E [-1,-1,3,-1,-1,3,-1,-1] 0 [0,1,2,3,6,4,5,7,8], .E [-1,-1,-1,3,-1,3,-1,-1] 0 [0,1,2,4,6,3,5,7,8], .E [-1,-1,-1,-1,3,3,-1,-1] 0 [0,1,2,5,6,3,4,7,8], .E [-1,-1,3,-1,-1,-1,3,-1] 0 [0,1,2,3,7,4,5,6,8], .E [-1,-1,-1,3,-1,-1,3,-1] 0 [0,1,2,4,7,3,5,6,8], .E [-1,-1,-1,-1,3,-1,3,-1] 0 [0,1,2,5,7,3,4,6,8], .E [-1,-1,-1,-1,-1,3,3,-1] 0 [0,1,2,6,7,3,4,5,8], .E [-1,-1,3,-1,-1,-1,-1,3] 0 [0,1,2,3,8,4,5,6,7], .E [-1,-1,-1,3,-1,-1,-1,3] 0 [0,1,2,4,8,3,5,6,7], .E [-1,-1,-1,-1,3,-1,-1,3] 0 [0,1,2,5,8,3,4,6,7], .E [-1,-1,-1,-1,-1,3,-1,3] 0 [0,1,2,6,8,3,4,5,7], .E [-1,-1,-1,-1,-1,-1,3,3] 0 [0,1,2,7,8,3,4,5,6], .P, .E [-1,3,-1,-1,-1,-1,-1] 0 [0,2,1,3,4,5,6,7], .E [-1,-1,3,-1,-1,-1,-1] 0 [0,3,1,2,4,5,6,7], .E [-1,-1,-1,3,-1,-1,-1] 0 [0,4,1,2,3,5,6,7], .E [-1,-1,-1,-1,3,-1,-1] 0 [0,5,1,2,3,4,6,7], .E [-1,-1,-1,-1,-1,3,-1] 0 [0,6,1,2,3,4,5,7], .E [-1,-1,-1,-1,-1,-1,3] 0 [0,7,1,2,3,4,5,6], .F 2046820352 2077665998, .P, .F 147849216 111852084, .D [3,-1,-1,-1,-1,-1] 147849216 21770330229964800 17016661153978050 [1835008,-786432,-786432,-786432,-786432,-786432], .E [-1,-5,-1,-1,-1,-1,-1] 0 [0,1,3,4,5,6,7], .E [-1,3,-1,-1,-1,-1,-1] 0 [0,1,3,4,5,6,7], .E [-1,7,-1,-1,-1,-1,-1] 0 [0,1,3,4,5,6,7], .D [-1,-1,3,-1,-1,-1,-1] 2076180480 4290486786116812800 3464825533284120869 [-9437184,-9437184,25165824,-11796480,-11796480,-11796480,-11796480], .E [-1,-1,-1,-5,-1,-1,-1,-1] 0 [0,1,2,5,6,7,8], .E [-1,3,-1,-5,-1,-1,-1,-1] 0 [0,1,3,5,6,7,8], .E [-1,-1,3,-5,-1,-1,-1,-1] 0 [0,1,2,5,6,7,8], .E [-1,-1,-5,3,-1,-1,-1,-1] 0 [0,1,2,5,6,7,8], .E [-1,-5,-1,3,-1,-1,-1,-1] 0 [0,1,3,5,6,7,8], .E [-1,-1,-1,3,-1,-1,-1,-1] 0 [0,1,2,5,6,7,8], .E [-1,3,-1,3,-1,-1,-1,-1] 0 [0,1,3,5,6,7,8], .E [-1,-1,3,3,-1,-1,-1,-1] 0 [0,1,2,5,6,7,8], .D [-1,-1,-1,-1,3,-1,-1,-1] 29019340800 837613455597895680000 698565429848755528945 [-141557760,-141557760,-141557760,-141557760,342097920,-176947200,-176947200,-176947200], .E [-1,-1,-1,-1,-1,-5,-1,-1,-1] 0 [0,1,2,3,7,8,9], .E [-1,3,-1,-1,-1,-5,-1,-1,-1] 0 [0,1,3,5,7,8,9], .E [-1,-1,3,-1,-1,-5,-1,-1,-1] 0 [0,1,2,4,7,8,9], .E [-1,-1,-1,3,-1,-5,-1,-1,-1] 0 [0,1,2,3,7,8,9], .E [-1,-1,-1,-1,3,-5,-1,-1,-1] 0 [0,1,2,3,7,8,9], .E [-1,-1,-1,-1,-5,3,-1,-1,-1] 0 [0,1,2,3,7,8,9], .E [-1,-1,-1,-5,-1,3,-1,-1,-1] 0 [0,1,2,3,7,8,9], .E [-1,-1,-5,-1,-1,3,-1,-1,-1] 0 [0,1,2,4,7,8,9], .E [-1,-5,-1,-1,-1,3,-1,-1,-1] 0 [0,1,3,5,7,8,9], .E [-1,-1,-1,-1,-1,3,-1,-1,-1] 0 [0,1,2,3,7,8,9], .E [-1,3,-1,-1,-1,3,-1,-1,-1] 0 [0,1,3,5,7,8,9], .E [-1,-1,3,-1,-1,3,-1,-1,-1] 0 [0,1,2,4,7,8,9], .E [-1,3,3,-1,-1,3,-1,-1,-1] 0 [0,1,4,5,7,8,9], .E [-1,-1,-1,3,-1,3,-1,-1,-1] 0 [0,1,2,3,7,8,9], .E [-1,3,-1,3,-1,3,-1,-1,-1] 0 [0,1,3,5,7,8,9], .E [-1,-1,-1,-1,3,3,-1,-1,-1] 0 [0,1,2,3,7,8,9], .E [-1,-1,3,-1,3,3,-1,-1,-1] 0 [0,1,2,4,7,8,9], .E [-1,-1,-1,3,3,3,-1,-1,-1] 0 [0,1,2,3,7,8,9], .D [-1,-1,-1,-1,-1,-1,3,-1,-1] 403439616000 161749069662781440000000 139181558949723892678241 [-2123366400,-2123366400,-2123366400,-2123366400,-2123366400,-2123366400,4600627200,-2654208000,-2654208000], .E [-1,-1,-1,-1,-1,-1,-1,-5,-1,-1] 0 [0,1,2,3,4,9,10], .E [-1,-1,-1,-1,-1,-1,-1,3,-1,-1] 0 [0,1,2,3,4,9,10], .E [-1,3,-1,-1,-1,-1,-1,3,-1,-1] 0 [0,1,3,4,7,9,10]]
def c15_13 : List Instr := [.E [-1,-1,3,-1,-1,-1,-1,3,-1,-1] 0 [0,1,2,4,6,9,10], .E [-1,3,3,-1,-1,-1,-1,3,-1,-1] 0 [0,1,4,6,7,9,10], .E [-1,-1,-1,3,-1,-1,-1,3,-1,-1] 0 [0,1,2,3,5,9,10], .E [-1,3,-1,3,-1,-1,-1,3,-1,-1] 0 [0,1,3,5,7,9,10], .E [-1,-1,3,3,-1,-1,-1,3,-1,-1] 0 [0,1,2,5,6,9,10], .E [-1,-1,-1,-1,3,-1,-1,3,-1,-1] 0 [0,1,2,3,4,9,10], .E [-1,3,-1,-1,3,-1,-1,3,-1,-1] 0 [0,1,3,4,7,9,10], .E [-1,-1,3,-1,3,-1,-1,3,-1,-1] 0 [0,1,2,4,6,9,10], .E [-1,-1,-1,-1,-1,3,-1,3,-1,-1] 0 [0,1,2,3,4,9,10], .E [-1,3,-1,-1,-1,3,-1,3,-1,-1] 0 [0,1,3,4,7,9,10], .E [-1,-1,-1,3,-1,3,-1,3,-1,-1] 0 [0,1,2,3,5,9,10], .E [-1,-1,-1,-1,3,3,-1,3,-1,-1] 0 [0,1,2,3,4,9,10], .E [-1,-1,-1,-1,-1,-1,3,3,-1,-1] 0 [0,1,2,3,4,9,10], .E [-1,-1,3,-1,-1,-1,3,3,-1,-1] 0 [0,1,2,4,6,9,10], .E [-1,-1,-1,3,-1,-1,3,3,-1,-1] 0 [0,1,2,3,5,9,10], .E [-1,-1,-1,-1,3,-1,3,3,-1,-1] 0 [0,1,2,3,4,9,10], .E [-1,-1,-1,-1,-1,3,3,3,-1,-1] 0 [0,1,2,3,4,9,10], .D [-1,-1,-1,-1,-1,-1,-1,-1,3,-1] 5573836800000 30839404501558886400000000 27331026526981123473408000 [-31850496000,-31850496000,-31850496000,-31850496000,-31850496000,-31850496000,-31850496000,-31850496000,61046784000,-39813120000], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1] 0 [0,1,2,3,4,5,11], .E [-1,3,-1,-1,-1,-1,-1,-1,-1,3,-1] 0 [0,1,3,4,5,9,11], .E [-1,-1,3,-1,-1,-1,-1,-1,-1,3,-1] 0 [0,1,2,4,5,8,11], .E [-1,3,3,-1,-1,-1,-1,-1,-1,3,-1] 0 [0,1,4,5,8,9,11], .E [-1,-1,-1,3,-1,-1,-1,-1,-1,3,-1] 0 [0,1,2,3,5,7,11], .E [-1,3,-1,3,-1,-1,-1,-1,-1,3,-1] 0 [0,1,3,5,7,9,11], .E [-1,-1,3,3,-1,-1,-1,-1,-1,3,-1] 0 [0,1,2,5,7,8,11], .E [-1,-1,-1,-1,3,-1,-1,-1,-1,3,-1] 0 [0,1,2,3,4,6,11], .E [-1,3,-1,-1,3,-1,-1,-1,-1,3,-1] 0 [0,1,3,4,6,9,11], .E [-1,-1,3,-1,3,-1,-1,-1,-1,3,-1] 0 [0,1,2,4,6,8,11], .E [-1,-1,-1,3,3,-1,-1,-1,-1,3,-1] 0 [0,1,2,3,6,7,11], .E [-1,-1,-1,-1,-1,3,-1,-1,-1,3,-1] 0 [0,1,2,3,4,5,11], .E [-1,3,-1,-1,-1,3,-1,-1,-1,3,-1] 0 [0,1,3,4,5,9,11], .E [-1,-1,3,-1,-1,3,-1,-1,-1,3,-1] 0 [0,1,2,4,5,8,11], .E [-1,-1,-1,3,-1,3,-1,-1,-1,3,-1] 0 [0,1,2,3,5,7,11], .E [-1,-1,-1,-1,-1,-1,3,-1,-1,3,-1] 0 [0,1,2,3,4,5,11], .E [-1,3,-1,-1,-1,-1,3,-1,-1,3,-1] 0 [0,1,3,4,5,9,11], .E [-1,-1,3,-1,-1,-1,3,-1,-1,3,-1] 0 [0,1,2,4,5,8,11], .E [-1,-1,-1,-1,3,-1,3,-1,-1,3,-1] 0 [0,1,2,3,4,6,11], .E [-1,-1,-1,-1,-1,3,3,-1,-1,3,-1] 0 [0,1,2,3,4,5,11], .E [-1,-1,-1,-1,-1,-1,-1,3,-1,3,-1] 0 [0,1,2,3,4,5,11], .E [-1,3,-1,-1,-1,-1,-1,3,-1,3,-1] 0 [0,1,3,4,5,9,11], .E [-1,-1,-1,3,-1,-1,-1,3,-1,3,-1] 0 [0,1,2,3,5,7,11], .E [-1,-1,-1,-1,3,-1,-1,3,-1,3,-1] 0 [0,1,2,3,4,6,11], .E [-1,-1,-1,-1,-1,3,-1,3,-1,3,-1] 0 [0,1,2,3,4,5,11], .E [-1,-1,-1,-1,-1,-1,3,3,-1,3,-1] 0 [0,1,2,3,4,5,11], .E [-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1] 0 [0,1,2,3,4,5,11], .E [-1,-1,3,-1,-1,-1,-1,-1,3,3,-1] 0 [0,1,2,4,5,8,11], .E [-1,-1,-1,3,-1,-1,-1,-1,3,3,-1] 0 [0,1,2,3,5,7,11], .E [-1,-1,-1,-1,3,-1,-1,-1,3,3,-1] 0 [0,1,2,3,4,6,11], .E [-1,-1,-1,-1,-1,3,-1,-1,3,3,-1] 0 [0,1,2,3,4,5,11], .E [-1,-1,-1,-1,-1,-1,3,-1,3,3,-1] 0 [0,1,2,3,4,5,11], .E [-1,-1,-1,-1,-1,-1,-1,3,3,3,-1] 0 [0,1,2,3,4,5,11], .D [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3] 76441190400000 5751954721178910720000000000 5344212180666651473783466667 [-477757440000,-477757440000,-477757440000,-477757440000,-477757440000,-477757440000,-477757440000,-477757440000,-477757440000,-477757440000,796262400000], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3] 0 [0,1,2,3,4,5,6], .E [-1,3,-1,-1,-1,-1,-1,-1,-1,-1,-1,3] 0 [0,1,3,4,5,6,11], .E [-1,-1,3,-1,-1,-1,-1,-1,-1,-1,-1,3] 0 [0,1,2,4,5,6,10], .E [-1,-1,-1,3,-1,-1,-1,-1,-1,-1,-1,3] 0 [0,1,2,3,5,6,9], .E [-1,-1,-1,-1,3,-1,-1,-1,-1,-1,-1,3] 0 [0,1,2,3,4,6,8], .E [-1,-1,-1,-1,-1,3,-1,-1,-1,-1,-1,3] 0 [0,1,2,3,4,5,7], .E [-1,-1,-1,-1,-1,-1,3,-1,-1,-1,-1,3] 0 [0,1,2,3,4,5,6], .E [-1,-1,-1,-1,-1,-1,-1,3,-1,-1,-1,3] 0 [0,1,2,3,4,5,6], .E [-1,-1,-1,-1,-1,-1,-1,-1,3,-1,-1,3] 0 [0,1,2,3,4,5,6], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,3] 0 [0,1,2,3,4,5,6], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] 0 [0,1,2,3,4,5,6], .D [-1,-1,-1,-1,-1,3,3,-1,-1,-1,-1,-1] 1031956070400000 1060200294207696823910400000000 993859867271935950099017142858 [-5733089280000,-5733089280000,-5733089280000,-5733089280000,-5733089280000,9555148800000,9555148800000,-5733089280000,-5733089280000,-5733089280000,-5733089280000,-5733089280000], .E [-1,-1,-1,-1,-1,-1,3,3,-1,-1,-1,-1,-1] 0 [0,1,2,3,4,5,6], .D [-1,-1,-1,-1,-1,3,-1,-1,3,-1,-1,-1,-1] 13869489586176000 191381298822977958099025920000000 180325934317820058785965670400000 [-68797071360000,-82556485632000,-82556485632000,-82556485632000,-82556485632000,123834728448000,-68797071360000,-68797071360000,123834728448000,-82556485632000,-82556485632000,-82556485632000,-82556485632000], .P, .E [-1,-1,-1,-1,3,-1,-1,-1,-1,3,-1,-1,-1] 0 [0,1,2,3,4,6,5,7,8,10,9,11,12,13], .E [-1,-1,-1,3,-1,-1,-1,-1,-1,-1,3,-1,-1] 0 [0,1,2,3,5,6,4,7,8,11,9,10,12,13], .E [-1,-1,3,-1,-1,-1,-1,-1,-1,-1,-1,3,-1] 0 [0,1,2,4,5,6,3,7,8,12,9,10,11,13], .E [-1,3,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3] 0 [0,1,3,4,5,6,2,7,8,13,9,10,11,12], .F 13759414272000000 13105640309470004, .D [3,-1,-1,-1,-1,-1,3,3,-1,-1,-1,-1,-1] 13759414272000000 187428266297432117084160000000000 180325934317820058785965670400000 [114661785600000,-68797071360000,-68797071360000,-68797071360000,-68797071360000,-68797071360000,114661785600000,114661785600000,-68797071360000,-68797071360000,-68797071360000,-68797071360000,-68797071360000], .P, .F 13319113015296000 13538884617221078, .P, .E [-1,-1,-1,-1,3,-1,-1,3,-1,-1,-1,-1] 0 [0,1,2,3,4,6,5,8,7,9,10,11,12], .E [-1,-1,-1,3,-1,-1,-1,-1,3,-1,-1,-1] 0 [0,1,2,3,5,6,4,9,7,8,10,11,12], .E [-1,-1,3,-1,-1,-1,-1,-1,-1,3,-1,-1] 0 [0,1,2,4,5,6,3,10,7,8,9,11,12], .E [-1,3,-1,-1,-1,-1,-1,-1,-1,-1,3,-1] 0 [0,1,3,4,5,6,2,11,7,8,9,10,12], .E [3,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3] 0 [0,2,3,4,5,6,1,12,7,8,9,10,11], .F 988639395840000 1044662581794293, .P, .F 75676778496000 69818709640048, .D [-1,-1,-1,-1,3,3,-1,-1,-1,-1,-1] 75676778496000 5705939083409479434240000000 5322684661029552050938938606 [-382205952000,-382205952000,-382205952000,-382205952000,732561408000,732561408000,-382205952000,-382205952000,-382205952000,-382205952000,-477757440000], .E [-1,-1,-1,-1,-1,3,3,-1,-1,-1,-1,-1] 4 [0,1,2,3,4,5,12], .E [-1,3,-1,-1,-1,3,3,-1,-1,-1,-1,-1] 4 [0,1,3,4,5,11,12], .E [-1,-1,3,-1,-1,3,3,-1,-1,-1,-1,-1] 4 [0,1,2,4,5,10,12], .E [-1,-1,-1,3,-1,3,3,-1,-1,-1,-1,-1] 4 [0,1,2,3,5,9,12], .E [-1,-1,-1,-1,3,3,3,-1,-1,-1,-1,-1] 4 [0,1,2,3,4,8,12], .E [-1,-1,-1,-1,-1,3,3,3,-1,-1,-1,-1] 4 [0,1,2,3,4,5,12], .E [-1,-1,-1,-1,-1,3,3,-1,3,-1,-1,-1] 4 [0,1,2,3,4,5,12], .E [-1,-1,-1,-1,-1,3,3,-1,-1,3,-1,-1] 4 [0,1,2,3,4,5,12], .E [-1,-1,-1,-1,-1,3,3,-1,-1,-1,3,-1] 4 [0,1,2,3,4,5,12], .E [-1,-1,-1,-1,-1,3,-1,-1,-1,-1,-1,3] 0 [0,1,2,3,4,5,8,9,10,11,7,12], .E [-1,-1,-1,-1,-1,-1,3,-1,-1,-1,-1,3] 0 [0,1,2,3,4,5,8,9,10,11,6,12], .D [-1,-1,-1,-1,3,-1,-1,3,-1,-1,-1,-1] 1023700421836800 1043600586744102027924602880000 981659380625425288090905070345 [-4586471424000,-5503765708800,-5503765708800,-5503765708800,9631589990400,-4586471424000,-4586471424000,9631589990400,-5503765708800,-5503765708800,-5503765708800,-6879707136000], .E [-1,-1,-1,-1,-1,3,-1,-1,3,-1,-1,-1,-1] 4 [0,1,2,3,4,5,13], .E [-1,-1,-1,-1,-1,3,-1,-1,-1,-1,-1,-1,3] 0 [0,1,2,3,4,5,10,11,12,7,9,13], .E [-1,-1,-1,-1,-1,-1,-1,-1,3,-1,-1,-1,3] 0 [0,1,2,3,4,5,10,11,12,7,6,13]]
def c15_14 : List Instr := [.D [-1,-1,-1,-1,3,-1,-1,-1,-1,3,-1,-1,-1] 13790235359969280 189266093821832921712897608908800 178883326843277498315677945036800 [-66045188505600,-66045188505600,-79254226206720,-79254226206720,125485858160640,-66045188505600,-66045188505600,-66045188505600,-66045188505600,125485858160640,-79254226206720,-79254226206720,-99067782758400], .P, .E [-1,-1,-1,3,-1,-1,-1,-1,-1,-1,3,-1,-1] 0 [0,1,2,3,5,4,6,7,8,9,11,10,12,13], .E [-1,-1,3,-1,-1,-1,-1,-1,-1,-1,-1,3,-1] 0 [0,1,2,4,5,3,6,7,8,9,12,10,11,13], .F 13671354020659200 13084536218794529, .D [-1,3,-1,-1,-1,-1,3,3,-1,-1,-1,-1,-1] 13671354020659200 186469724065720449704279408640000 178883326843277498315677945036800 [-55037657088000,115579079884800,-66045188505600,-66045188505600,-66045188505600,-55037657088000,115579079884800,115579079884800,-55037657088000,-66045188505600,-66045188505600,-66045188505600,-82556485632000], .P, .E [3,-1,-1,-1,-1,3,-1,-1,3,-1,-1,-1,-1] 0 [0,2,1,3,4,5,7,6,9,8,10,11,12,13], .F 13464412430008320 13285639293445720, .D [-1,-1,3,-1,-1,-1,-1,-1,-1,-1,-1,-1,3] 13464412430008320 179897984696906806589248241664000 178883326843277498315677945036800 [-60541422796800,-60541422796800,200337071800320,-72649707356160,-72649707356160,-60541422796800,-60541422796800,-60541422796800,-60541422796800,-72649707356160,-72649707356160,-140896402145280,165112971264000], .P, .E [-1,-1,-1,3,-1,-1,-1,-1,-1,-1,-1,-1,3] 0 [0,1,2,4,3,5,6,7,8,9,10,12,11,13], .E [-1,-1,-1,-1,3,-1,-1,-1,-1,-1,-1,-1,3] 0 [0,1,2,5,3,4,6,7,8,9,11,12,10,13], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,-1,3] 0 [0,1,2,10,3,4,6,7,8,9,11,12,5,13], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,3] 0 [0,1,2,11,3,5,6,7,8,9,10,12,4,13], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] 0 [0,1,2,12,4,5,6,7,8,9,10,11,3,13], .D [-1,-1,-1,-1,3,-1,-1,-1,-1,3,-1,-1,3] 13393964228935680 178883326843277498315677945036800 178883326843277498315677945036800 [-38526359961600,-38526359961600,-46231631953920,-46231631953920,158508452413440,-38526359961600,-38526359961600,-38526359961600,-38526359961600,158508452413440,-46231631953920,-46231631953920,198135565516800], .P, .E [-1,-1,-1,3,-1,-1,-1,-1,-1,-1,3,-1,3] 0 [0,1,2,3,5,4,6,7,8,9,11,10,12,13], .E [-1,-1,3,-1,-1,-1,-1,-1,-1,-1,-1,3,3] 0 [0,1,2,4,5,3,6,7,8,9,12,10,11,13], .P, .E [-1,-1,-1,3,-1,-1,-1,-1,3,-1,-1,-1] 0 [0,1,2,3,5,4,6,7,9,8,10,11,12], .E [-1,-1,3,-1,-1,-1,-1,-1,-1,3,-1,-1] 0 [0,1,2,4,5,3,6,7,10,8,9,11,12], .E [-1,3,-1,-1,-1,-1,-1,-1,-1,-1,3,-1] 0 [0,1,3,4,5,2,6,7,11,8,9,10,12], .F 1013610184704000 974047917187939, .D [3,-1,-1,-1,-1,3,3,-1,-1,-1,-1,-1] 1013610184704000 1016277710590520812634112000000 998115542638024961085342770361 [8790736896000,-4586471424000,-4586471424000,-4586471424000,-4586471424000,8790736896000,8790736896000,-4586471424000,-4586471424000,-4586471424000,-4586471424000,-5733089280000], .D [3,3,-1,-1,-1,-1,3,3,-1,-1,-1,-1,-1] 13429188329472000 178859693862493314283575705600000 177120139929947702185326280704000 [105488842752000,105488842752000,-55037657088000,-55037657088000,-55037657088000,-55037657088000,105488842752000,105488842752000,-55037657088000,-55037657088000,-55037657088000,-55037657088000,-68797071360000], .P, .F 13346020314316800 13271382461477597, .D [-1,-1,3,-1,-1,-1,-1,-1,-1,-1,-1,-1,3] 13346020314316800 177120139929947702185326280704000 177120139929947702185326280704000 [-50451185664000,-50451185664000,199664389324800,-70631659929600,-70631659929600,-70631659929600,-50451185664000,-50451185664000,-70631659929600,-70631659929600,-70631659929600,-138205672243200,165112971264000], .P, .E [-1,-1,-1,3,-1,-1,-1,-1,-1,-1,-1,-1,3] 0 [0,1,2,4,3,5,6,7,8,9,10,12,11,13], .E [-1,-1,-1,-1,3,-1,-1,-1,-1,-1,-1,-1,3] 0 [0,1,2,5,3,4,6,7,8,9,11,12,10,13], .E [-1,-1,-1,-1,-1,3,-1,-1,-1,-1,-1,-1,3] 0 [0,1,2,6,3,4,5,7,8,10,11,12,9,13], .E [-1,-1,-1,-1,-1,-1,-1,-1,3,-1,-1,-1,3] 0 [0,1,2,9,3,4,5,7,8,10,11,12,6,13], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,-1,3] 0 [0,1,2,10,3,4,6,7,8,9,11,12,5,13], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,3] 0 [0,1,2,11,3,5,6,7,8,9,10,12,4,13], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] 0 [0,1,2,12,4,5,6,7,8,9,10,11,3,13], .P, .F 998933476147200 1002880342016377, .P, .E [-1,-1,-1,3,-1,-1,3,-1,-1,-1,-1] 0 [0,1,2,3,5,4,7,6,8,9,10,11], .E [-1,-1,3,-1,-1,-1,-1,3,-1,-1,-1] 0 [0,1,2,4,5,3,8,6,7,9,10,11], .E [-1,3,-1,-1,-1,-1,-1,-1,3,-1,-1] 0 [0,1,3,4,5,2,9,6,7,8,10,11], .E [3,-1,-1,-1,-1,-1,-1,-1,-1,3,-1] 0 [0,2,3,4,5,1,10,6,7,8,9,11], .F 73808216064000 75256774554988, .P, .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,3] 0 [0,1,2,3,4,5,6,7,8,10,9], .F 5503765708800 5045118785390, .D [-1,-1,-1,3,3,-1,-1,-1,-1,-1] 5503765708800 30197944887926461562880000 28025850283933671162216162 [-25480396800,-25480396800,-25480396800,55207526400,55207526400,-25480396800,-25480396800,-25480396800,-31850496000,-31850496000], .E [-1,-1,-1,-1,3,3,-1,-1,-1,-1,-1] 14 [0,1,2,3,4,10,11], .E [-1,3,-1,-1,3,3,-1,-1,-1,-1,-1] 14 [0,1,3,4,9,10,11], .E [-1,-1,3,-1,3,3,-1,-1,-1,-1,-1] 14 [0,1,2,4,8,10,11], .E [-1,-1,-1,3,3,3,-1,-1,-1,-1,-1] 14 [0,1,2,3,7,10,11], .E [-1,-1,-1,-1,3,3,3,-1,-1,-1,-1] 14 [0,1,2,3,4,10,11], .E [-1,-1,-1,-1,3,3,-1,3,-1,-1,-1] 14 [0,1,2,3,4,10,11], .E [-1,-1,-1,-1,3,3,-1,-1,3,-1,-1] 14 [0,1,2,3,4,10,11], .E [-1,-1,-1,-1,3,-1,-1,-1,-1,3,-1] 0 [0,1,2,3,4,7,8,9,6,10,11], .E [-1,-1,-1,-1,-1,3,-1,-1,-1,3,-1] 0 [0,1,2,3,4,7,8,9,5,10,11], .E [-1,-1,-1,-1,3,-1,-1,-1,-1,-1,3] 0 [0,1,2,3,4,7,8,9,6,11,10], .E [-1,-1,-1,-1,-1,3,-1,-1,-1,-1,3] 0 [0,1,2,3,4,7,8,9,5,11,10], .D [-1,-1,-1,3,-1,-1,3,-1,-1,-1,-1] 74851213639680 5583317663667505102376140800 5235881540341475070443520000 [-305764761600,-366917713920,-366917713920,733835427840,-305764761600,-305764761600,733835427840,-366917713920,-366917713920,-458647142400,-458647142400], .E [-1,-1,-1,-1,3,-1,-1,3,-1,-1,-1,-1] 14 [0,1,2,3,4,11,12], .E [-1,-1,-1,-1,3,-1,-1,-1,-1,-1,3,-1] 0 [0,1,2,3,4,9,10,6,8,11,12], .E [-1,-1,-1,-1,-1,-1,-1,3,-1,-1,3,-1] 0 [0,1,2,3,4,9,10,6,5,11,12], .E [-1,-1,-1,-1,3,-1,-1,-1,-1,-1,-1,3] 0 [0,1,2,3,4,9,10,6,8,12,11], .E [-1,-1,-1,-1,-1,-1,-1,3,-1,-1,-1,3] 0 [0,1,2,3,4,9,10,6,5,12,11], .D [-1,-1,-1,3,-1,-1,-1,-1,3,-1,-1,-1] 1014454095446016 1025097123049353936796259450880 968862303890312217082126663680 [-4403012567040,-4403012567040,-5283615080448,9686627647488,-4403012567040,-4403012567040,-4403012567040,-4403012567040,9686627647488,-5283615080448,-6604518850560,-6604518850560], .E [-1,-1,-1,-1,3,-1,-1,-1,-1,3,-1,-1,-1] 14 [0,1,2,3,4,12,13], .E [-1,-1,-1,-1,3,-1,-1,-1,-1,-1,-1,3,-1] 0 [0,1,2,3,4,11,7,6,10,12,13], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,3,-1] 0 [0,1,2,3,4,11,7,6,5,12,13], .E [-1,-1,-1,-1,3,-1,-1,-1,-1,-1,-1,-1,3] 0 [0,1,2,3,4,11,7,6,10,13,12], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,-1,3] 0 [0,1,2,3,4,11,7,6,5,13,12], .D [-1,-1,-1,3,-1,-1,-1,-1,-1,-1,3,-1,-1] 13695130288521216 185241080118095017284594649006080 177267606471789830588955692630016 [-63403380965376,-63403380965376,-63403380965376,126806761930752,-63403380965376,-63403380965376,-63403380965376,-63403380965376,-63403380965376,-63403380965376,126806761930752,-95105071448064,-95105071448064], .P, .F 13568323526590464 13064812769565113, .D [-1,-1,3,-1,-1,-1,3,3,-1,-1,-1,-1,-1] 13568323526590464 183697404450444225473889693597696 177267606471789830588955692630016 [-52836150804480,-52836150804480,116239531769856,-63403380965376,-52836150804480,-52836150804480,116239531769856,116239531769856,-52836150804480,-52836150804480,-63403380965376,-79254226206720,-79254226206720], .P, .E [-1,3,-1,-1,-1,3,-1,-1,3,-1,-1,-1,-1] 0 [0,1,3,2,4,5,7,6,9,8,10,11,12,13], .E [3,-1,-1,-1,3,-1,-1,-1,-1,3,-1,-1,-1] 0 [0,2,3,1,4,6,7,5,10,8,9,11,12,13], .D [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] 13568323526590464 182153728782793433663184738189312 177267606471789830588955692630016 [-52836150804480,-52836150804480,-52836150804480,-63403380965376,-52836150804480,-52836150804480,-52836150804480,-52836150804480,-52836150804480,-52836150804480,-63403380965376,174359297654784,174359297654784], .P, .D [-1,-1,-1,3,-1,-1,-1,-1,-1,-1,-1,3,-1] 13367546153533440 178444619192465836673574220333056 177267606471789830588955692630016 [-58119765884928,-58119765884928,-58119765884928,200777373057024,-58119765884928,-58119765884928,-58119765884928,-58119765884928,-58119765884928,-58119765884928,-137373992091648,166433875034112,-87179648827392], .P, .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1] 0 [0,1,2,3,11,5,6,7,8,9,10,4,12,13], .E [-1,-1,-1,3,-1,-1,-1,-1,-1,-1,-1,-1,3] 0 [0,1,2,3,4,5,6,7,8,9,10,11,13,12], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,3] 0 [0,1,2,3,11,5,6,7,8,9,10,4,13,12], .F 13283008312246272 13345441206142884, .P, .E [-1,-1,3,-1,-1,-1,-1,-1,-1,3,-1,-1] 0 [0,1,2,4,3,5,6,7,8,10,9,11,12], .F 1003886865285120 971460462049049, .D [-1,3,-1,-1,-1,3,3,-1,-1,-1,-1,-1] 1003886865285120 1005850186325433453929457254400 977116045666573068210611360029 [-3669177139200,8806025134080,-4403012567040,-4403012567040,-3669177139200,8806025134080,8806025134080,-3669177139200,-4403012567040,-4403012567040,-5503765708800,-5503765708800], .D [-1,3,-1,-1,-1,3,-1,-1,3,-1,-1,-1,-1] 13437994354606080 180199716488980838010822485606400 175421068904375353186987404165120 [-44030125670400,115945997598720,-44030125670400,-61642175938560,-61642175938560,115945997598720,-44030125670400,-44030125670400,115945997598720,-61642175938560,-61642175938560,-77052719923200,-77052719923200], .P, .D [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] 13437994354606080 178643831966705493255627001036800 175421068904375353186987404165120 [-44030125670400,-51368479948800,-44030125670400,-61642175938560,-61642175938560,-51368479948800,-44030125670400,-44030125670400,-51368479948800,-61642175938560,-61642175938560,173918996398080,173918996398080], .P, .F 13314710002728960 13174982321689422, .D [3,-1,3,-1,-1,-1,3,3,-1,-1,-1,-1,-1] 13314710002728960 175970539469341491812609304821760 175421068904375353186987404165120 [105672301608960,-44030125670400,105672301608960,-52836150804480,-52836150804480,-44030125670400,105672301608960,105672301608960,-44030125670400,-52836150804480,-52836150804480,-66045188505600,-66045188505600], .P, .F 13241619994116096 13247704509140391]
def c15_15 : List Instr := [.P, .E [3,-1,-1,-1,3,-1,-1,3,-1,-1,-1,-1] 0 [0,2,1,3,4,6,5,8,7,9,10,11,12], .D [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] 1003886865285120 996622202964649660774141132800 986163416459782078101450354103 [-3669177139200,-3669177139200,-4403012567040,-4403012567040,-3669177139200,-3669177139200,-3669177139200,-3669177139200,-4403012567040,-4403012567040,13209037701120,13209037701120], .D [3,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] 13314710002728960 175673506969634380541162894131200 175421068904375353186987404165120 [105672301608960,-44030125670400,-44030125670400,-52836150804480,-52836150804480,-44030125670400,-44030125670400,-44030125670400,-44030125670400,-52836150804480,-52836150804480,158508452413440,158508452413440], .P, .P, .F 989650457985024 999610970623393, .P, .E [-1,-1,3,-1,-1,-1,-1,3,-1,-1,-1] 0 [0,1,2,4,3,5,6,8,7,9,10,11], .E [-1,3,-1,-1,-1,-1,-1,-1,3,-1,-1] 0 [0,1,3,4,2,5,6,9,7,8,10,11], .F 73995072307200 71906541071998, .D [3,-1,-1,-1,3,3,-1,-1,-1,-1,-1] 73995072307200 5465921516804125847715840000 5338947002570642903017389770 [662490316800,-305764761600,-305764761600,-305764761600,662490316800,662490316800,-305764761600,-305764761600,-305764761600,-382205952000,-382205952000], .D [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] 993123945676800 975231691581121028507566080000 974312392344824241295537355888 [-3057647616000,-3057647616000,-4280706662400,-4280706662400,-4280706662400,-3057647616000,-3057647616000,-4280706662400,-4280706662400,-4280706662400,13147884748800,13147884748800], .D [-1,3,3,-1,-1,-1,3,3,-1,-1,-1,-1,-1] 13179684284006400 173540336196823570647945628876800 173540336196823570647945628876800 [-36691771392000,105183077990400,105183077990400,-51368479948800,-51368479948800,-51368479948800,105183077990400,105183077990400,-51368479948800,-51368479948800,-51368479948800,-55037657088000,-55037657088000], .P, .D [3,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] 13179684284006400 173540336196823570647945628876800 173540336196823570647945628876800 [105183077990400,-36691771392000,-36691771392000,-51368479948800,-51368479948800,-51368479948800,-36691771392000,-36691771392000,-51368479948800,-51368479948800,-51368479948800,157774616985600,157774616985600], .P, .P, .F 983339473305600 989454055236620, .P, .D [-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] 73995072307200 5412070073288814263009280000 5412070073288814263009280001 [-254803968000,-305764761600,-305764761600,-305764761600,-254803968000,-254803968000,-305764761600,-305764761600,-305764761600,993735475200,993735475200], .P, .F 72986048593920 74930259949429, .P, .E [-1,-1,3,-1,-1,3,-1,-1,-1,-1] 0 [0,1,2,4,3,6,5,7,8,9,10], .E [-1,3,-1,-1,-1,-1,3,-1,-1,-1] 0 [0,1,3,4,2,7,5,6,8,9,10], .E [3,-1,-1,-1,-1,-1,-1,3,-1,-1] 0 [0,2,3,4,1,8,5,6,7,9,10], .F 5435817984000 5302144061683, .D [-1,-1,-1,-1,-1,-1,-1,-1,3,3] 5435817984000 29194636261475745792000000 29194636261475745792000001 [-21233664000,-21233664000,-21233664000,-21233664000,-21233664000,-21233664000,-21233664000,-21233664000,74317824000,74317824000], .P, .F 5364331315200 5590475845780, .P, .E [-1,-1,-1,-1,-1,-1,-1,3,-1] 0 [0,1,2,3,4,5,6,8,7,9], .E [-1,-1,-1,-1,-1,-1,-1,-1,3] 0 [0,1,2,3,4,5,6,9,7,8], .F 397494190080 362393808349, .D [-1,-1,3,3,-1,-1,-1,-1,-1] 397494190080 157586110749860482252800 145574761499782765891423 [-1698693120,-1698693120,4105175040,4105175040,-1698693120,-1698693120,-2123366400,-2123366400,-2123366400], .E [-1,-1,-1,3,3,-1,-1,-1,-1,-1] 34 [0,1,2,3,8,9,10], .E [-1,3,-1,3,3,-1,-1,-1,-1,-1] 34 [0,1,3,7,8,9,10], .E [-1,-1,3,3,3,-1,-1,-1,-1,-1] 34 [0,1,2,6,8,9,10], .E [-1,-1,-1,3,3,3,-1,-1,-1,-1] 34 [0,1,2,3,8,9,10], .E [-1,-1,-1,3,3,-1,3,-1,-1,-1] 34 [0,1,2,3,8,9,10], .E [-1,-1,-1,3,-1,-1,-1,3,-1,-1] 0 [0,1,2,3,6,7,5,8,9,10], .E [-1,-1,-1,-1,3,-1,-1,3,-1,-1] 0 [0,1,2,3,6,7,4,8,9,10], .E [-1,-1,-1,3,-1,-1,-1,-1,3,-1] 0 [0,1,2,3,6,7,5,9,8,10], .E [-1,-1,-1,-1,3,-1,-1,-1,3,-1] 0 [0,1,2,3,6,7,4,9,8,10], .E [-1,-1,-1,3,-1,-1,-1,-1,-1,3] 0 [0,1,2,3,6,7,5,10,8,9], .E [-1,-1,-1,-1,3,-1,-1,-1,-1,3] 0 [0,1,2,3,6,7,4,10,8,9], .D [-1,-1,3,-1,-1,3,-1,-1,-1,-1] 5430382166016 29402888159360125249781760 27481556653230445613704195 [-20384317440,-24461180928,55037657088,-20384317440,-20384317440,55037657088,-24461180928,-30576476160,-30576476160,-30576476160], .E [-1,-1,-1,3,-1,-1,3,-1,-1,-1,-1] 34 [0,1,2,3,9,10,11], .E [-1,-1,-1,3,-1,-1,-1,-1,3,-1,-1] 0 [0,1,2,3,8,5,7,9,10,11], .E [-1,-1,-1,-1,-1,-1,3,-1,3,-1,-1] 0 [0,1,2,3,8,5,4,9,10,11], .E [-1,-1,-1,3,-1,-1,-1,-1,-1,3,-1] 0 [0,1,2,3,8,5,7,10,9,11], .E [-1,-1,-1,-1,-1,-1,3,-1,-1,3,-1] 0 [0,1,2,3,8,5,4,10,9,11], .E [-1,-1,-1,3,-1,-1,-1,-1,-1,-1,3] 0 [0,1,2,3,8,5,7,11,9,10], .E [-1,-1,-1,-1,-1,-1,3,-1,-1,-1,3] 0 [0,1,2,3,8,5,4,11,9,10], .D [-1,-1,3,-1,-1,-1,-1,3,-1,-1,-1] 73970611126272 5394105231732106318351171584 5262204821378526497925951579 [-293534171136,-293534171136,733835427840,-293534171136,-293534171136,-293534171136,-293534171136,733835427840,-440301256704,-440301256704,-440301256704], .E [-1,-1,-1,3,-1,-1,-1,-1,3,-1,-1,-1] 34 [0,1,2,3,10,11,12], .E [-1,-1,-1,3,-1,-1,-1,-1,-1,3,-1,-1] 0 [0,1,2,3,6,5,9,10,11,12], .E [-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1,-1] 0 [0,1,2,3,6,5,4,10,11,12], .E [-1,-1,-1,3,-1,-1,-1,-1,-1,-1,3,-1] 0 [0,1,2,3,6,5,9,11,10,12], .E [-1,-1,-1,-1,-1,-1,-1,-1,3,-1,3,-1] 0 [0,1,2,3,6,5,4,11,10,12], .E [-1,-1,-1,3,-1,-1,-1,-1,-1,-1,-1,3] 0 [0,1,2,3,6,5,9,12,10,11], .E [-1,-1,-1,-1,-1,-1,-1,-1,3,-1,-1,3] 0 [0,1,2,3,6,5,4,12,10,11], .D [-1,-1,3,-1,-1,3,3,-1,-1,-1,-1,-1] 993319635124224 984897235870947900059151237120 964302951872004865472328420557 [-3522410053632,-3522410053632,8806025134080,-3522410053632,-3522410053632,8806025134080,8806025134080,-3522410053632,-3522410053632,-5283615080448,-5283615080448,-5283615080448], .D [-1,-1,3,-1,-1,3,-1,-1,3,-1,-1,-1,-1] 13314710002728960 176931316772905396090626191130624 173574531336960875785019115700224 [-42268920643584,-49313740750848,116239531769856,-42268920643584,-49313740750848,116239531769856,-42268920643584,-42268920643584,116239531769856,-49313740750848,-73970611126272,-73970611126272,-73970611126272], .P, .E [-1,3,-1,-1,3,-1,-1,-1,-1,3,-1,-1,-1] 0 [0,1,3,2,4,6,5,7,8,10,9,11,12,13], .D [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1] 13314710002728960 175335827917335769832571185135616 173574531336960875785019115700224 [-42268920643584,-49313740750848,-49313740750848,-42268920643584,-49313740750848,-49313740750848,-42268920643584,-42268920643584,-49313740750848,-49313740750848,174359297654784,174359297654784,-73970611126272], .P, .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,3] 0 [0,1,2,3,4,5,6,7,8,9,10,11,13,12], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] 0 [0,1,2,3,4,5,6,7,8,9,10,12,13,11], .D [3,-1,-1,3,-1,-1,3,3,-1,-1,-1,-1,-1] 13187903240798208 173574531336960875785019115700224 173574531336960875785019115700224 [105672301608960,-42268920643584,-42268920643584,105672301608960,-42268920643584,-42268920643584,105672301608960,105672301608960,-42268920643584,-42268920643584,-63403380965376,-63403380965376,-63403380965376], .P, .P, .E [-1,3,-1,-1,3,-1,-1,3,-1,-1,-1,-1] 0 [0,1,3,2,4,6,5,8,7,9,10,11,12], .E [3,-1,-1,3,-1,-1,-1,-1,3,-1,-1,-1] 0 [0,2,3,1,5,6,4,9,7,8,10,11,12], .D [-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1] 993319635124224 975517262195986491487159320576 973575095640004912255716193832 [-3522410053632,-3522410053632,-3522410053632,-3522410053632,-3522410053632,-3522410053632,-3522410053632,-3522410053632,-3522410053632,13209037701120,13209037701120,-5283615080448], .D [3,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1] 13187903240798208 173574531336960875785019115700224 173574531336960875785019115700224 [105672301608960,-42268920643584,-42268920643584,-42268920643584,-42268920643584,-42268920643584,-42268920643584,-42268920643584,-42268920643584,-42268920643584,158508452413440,158508452413440,-63403380965376], .P, .P, .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,3] 0 [0,1,2,3,4,5,6,7,8,9,10,12,11], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] 0 [0,1,2,3,4,5,6,7,8,9,11,12,10], .P, .F 73090008612864 71666158361568, .D [-1,3,-1,-1,3,3,-1,-1,-1,-1,-1] 73090008612864 5333533128066083847873232896 5255017858739208689510154506 [-244611809280,660451885056,-293534171136,-244611809280,660451885056,660451885056,-244611809280,-293534171136,-366917713920,-366917713920,-366917713920], .D [-1,3,-1,-1,3,-1,-1,3,-1,-1,-1,-1] 982165336621056 962959967191312074918944833536 952114933582891147401875085209 [-2935341711360,8757102772224,-2935341711360,-4109478395904,8757102772224,-2935341711360,-2935341711360,8757102772224,-4109478395904,-5136847994880,-5136847994880,-5136847994880], .D [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1] 13174987737268224 171650970604622799694753507049472 171625408349134482971830366765056 [-41094783959040,-41094783959040,-41094783959040,-41094783959040,-57532697542656,-41094783959040,-41094783959040,-41094783959040,-41094783959040,-57532697542656,173625462226944,173625462226944,-71915871928320], .P, .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,3] 0 [0,1,2,3,4,5,6,7,8,9,10,11,13,12], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] 0 [0,1,2,3,4,5,6,7,8,9,10,12,13,11], .F 13047006838652928 13154389391494670, .P, .D [-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1] 982165336621056 953605842209238015907612065792 953605842209238015907612065793 [-2935341711360,-3424565329920,-2935341711360,-4109478395904,-3424565329920,-2935341711360,-2935341711360,-3424565329920,-4109478395904,13135654158336,13135654158336,-5136847994880], .P, .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,3] 0 [0,1,2,3,4,5,6,7,8,9,10,12,11], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] 0 [0,1,2,3,4,5,6,7,8,9,11,12,10], .F 972185174802432 987677178419481, .P, .E [3,-1,-1,3,-1,-1,3,-1,-1,-1,-1] 0 [0,2,1,3,5,4,7,6,8,9,10,11], .D [-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1] 73090008612864 5279337035312274269024550912 5279337035312274269024550913 [-244611809280,-244611809280,-293534171136,-244611809280,-244611809280,-244611809280,-244611809280,-293534171136,990677827584,990677827584,-366917713920]]
def c15_16 : List Instr := [.P, .E [-1,-1,-1,-1,-1,-1,-1,-1,3,-1,3] 0 [0,1,2,3,4,5,6,7,8,9,11,10], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] 0 [0,1,2,3,4,5,6,7,8,10,11,9], .F 72111561375744 74623130959894, .P, .E [-1,3,-1,-1,-1,-1,3,-1,-1,-1] 0 [0,1,3,2,4,5,7,6,8,9,10], .F 5361075486720 5280954582483, .D [3,-1,-1,3,3,-1,-1,-1,-1,-1] 5361075486720 28699578334560616080998400 28434745210662576642805637 [49262100480,-20384317440,-20384317440,49262100480,49262100480,-20384317440,-20384317440,-25480396800,-25480396800,-25480396800], .D [-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1] 72201252372480 5151109967009430272527564800 5151109967009430272527564801 [-203843174400,-203843174400,-285380444160,-285380444160,-203843174400,-203843174400,-285380444160,-285380444160,983543316480,983543316480,-356725555200], .P, .E [-1,-1,-1,-1,-1,-1,-1,-1,3,-1,3] 0 [0,1,2,3,4,5,6,7,8,9,11,10], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] 0 [0,1,2,3,4,5,6,7,8,10,11,9], .P, .D [-1,-1,-1,-1,-1,-1,-1,3,3,-1] 5361075486720 28391677720017052159180800 28391677720017052159180801 [-16986931200,-20384317440,-20384317440,-16986931200,-16986931200,-20384317440,-20384317440,73893150720,73893150720,-25480396800], .P, .E [-1,-1,-1,-1,-1,-1,-1,3,-1,3] 0 [0,1,2,3,4,5,6,7,8,10,9], .E [-1,-1,-1,-1,-1,-1,-1,-1,3,3] 0 [0,1,2,3,4,5,6,7,9,10,8], .F 5291768807424 5563097530327, .P, .E [-1,3,-1,-1,3,-1,-1,-1,-1] 0 [0,1,3,2,5,4,6,7,8,9], .E [3,-1,-1,-1,-1,3,-1,-1,-1] 0 [0,2,3,1,6,4,5,7,8,9], .F 392114995200 387942572138, .D [-1,-1,-1,-1,-1,-1,3,3,-1] 392114995200 151890078750002380800000 151890078750002380800001 [-1415577600,-1415577600,-1415577600,-1415577600,-1415577600,-1415577600,5485363200,5485363200,-1769472000], .P, .E [-1,-1,-1,-1,-1,-1,3,-1,3] 0 [0,1,2,3,4,5,6,7,9,8], .E [-1,-1,-1,-1,-1,-1,-1,3,3] 0 [0,1,2,3,4,5,6,8,9,7], .P, .E [-1,-1,-1,-1,-1,3,-1,-1] 0 [0,1,2,3,4,6,5,7,8], .E [-1,-1,-1,-1,-1,-1,3,-1] 0 [0,1,2,3,4,7,5,6,8], .E [-1,-1,-1,-1,-1,-1,-1,3] 0 [0,1,2,3,4,8,5,6,7], .F 28538044416 25908504484, .D [-1,3,3,-1,-1,-1,-1,-1] 28538044416 812573221767390167040 747818352930211660990 [-113246208,301989888,301989888,-113246208,-141557760,-141557760,-141557760,-141557760], .E [-1,-1,3,3,-1,-1,-1,-1,-1] 53 [0,1,2,6,7,8,9], .E [-1,3,3,3,-1,-1,-1,-1,-1] 53 [0,1,5,6,7,8,9], .E [-1,-1,3,3,3,-1,-1,-1,-1] 53 [0,1,2,6,7,8,9], .E [-1,-1,3,-1,-1,3,-1,-1,-1] 0 [0,1,2,5,4,6,7,8,9], .E [-1,-1,-1,3,-1,3,-1,-1,-1] 0 [0,1,2,5,3,6,7,8,9], .E [-1,-1,3,-1,-1,-1,3,-1,-1] 0 [0,1,2,5,4,7,6,8,9], .E [-1,-1,-1,3,-1,-1,3,-1,-1] 0 [0,1,2,5,3,7,6,8,9], .E [-1,-1,3,-1,-1,-1,-1,3,-1] 0 [0,1,2,5,4,8,6,7,9], .E [-1,-1,-1,3,-1,-1,-1,3,-1] 0 [0,1,2,5,3,8,6,7,9], .E [-1,-1,3,-1,-1,-1,-1,-1,3] 0 [0,1,2,5,4,9,6,7,8], .E [-1,-1,-1,3,-1,-1,-1,-1,3] 0 [0,1,2,5,3,9,6,7,8], .D [-1,3,-1,-1,3,-1,-1,-1,-1] 391378894848 150784041842872437178368 150136440960292211499432 [-1358954496,4076863488,-1358954496,-1358954496,4076863488,-2038431744,-2038431744,-2038431744,-2038431744], .D [-1,3,-1,3,3,-1,-1,-1,-1,-1] 5283615080448 27878293958504415051644928 27878293958504415051644929 [-16307453952,48922361856,-16307453952,48922361856,48922361856,-16307453952,-24461180928,-24461180928,-24461180928,-24461180928], .P, .E [3,-1,3,-1,-1,3,-1,-1,-1,-1] 0 [0,2,1,4,3,6,5,7,8,9,10], .D [-1,-1,-1,-1,-1,-1,3,3,-1,-1] 5283615080448 27878293958504415051644928 27878293958504415051644929 [-16307453952,-16307453952,-16307453952,-16307453952,-16307453952,-16307453952,73383542784,73383542784,-24461180928,-24461180928], .P, .E [-1,-1,-1,-1,-1,-1,3,-1,3,-1] 0 [0,1,2,3,4,5,6,7,9,8,10], .E [-1,-1,-1,-1,-1,-1,-1,3,3,-1] 0 [0,1,2,3,4,5,6,8,9,7,10], .E [-1,-1,-1,-1,-1,-1,3,-1,-1,3] 0 [0,1,2,3,4,5,6,7,10,8,9], .E [-1,-1,-1,-1,-1,-1,-1,3,-1,3] 0 [0,1,2,3,4,5,6,8,10,7,9], .E [-1,-1,-1,-1,-1,-1,-1,-1,3,3] 0 [0,1,2,3,4,5,6,9,10,7,8], .P, .F 385943076864 386279583452, .P, .E [3,-1,-1,3,-1,-1,-1,-1] 0 [0,2,1,4,3,5,6,7,8], .F 28122808320 28290165066, .P, .E [-1,-1,-1,3,-1,-1,-1] 0 [0,1,2,4,3,5,6,7], .E [-1,-1,-1,-1,3,-1,-1] 0 [0,1,2,5,3,4,6,7], .E [-1,-1,-1,-1,-1,3,-1] 0 [0,1,2,6,3,4,5,7], .E [-1,-1,-1,-1,-1,-1,3] 0 [0,1,2,7,3,4,5,6], .F 2038431744 1845257357, .D [3,3,-1,-1,-1,-1,-1] 2038431744 4085380588536594432 4085380588536594433 [22020096,22020096,-9437184,-9437184,-9437184,-9437184,-9437184], .P, .F 2006974464 2057487643, .P, .E [-1,3,-1,-1,-1,-1] 0 [0,2,1,3,4,5,6], .E [-1,-1,3,-1,-1,-1] 0 [0,3,1,2,4,5,6], .E [-1,-1,-1,3,-1,-1] 0 [0,4,1,2,3,5,6], .E [-1,-1,-1,-1,3,-1] 0 [0,5,1,2,3,4,6], .E [-1,-1,-1,-1,-1,3] 0 [0,6,1,2,3,4,5], .F 142606336 149308907, .P, .F 10223616 7530257, .D [3,-1,-1,-1,-1] 10223616 104174431764480 79067431893158 [131072,-49152,-49152,-49152,-49152], .E [-1,-5,-1,-1,-1,-1] 0 [0,1,3,4,5,6], .E [-1,3,-1,-1,-1,-1] 0 [0,1,3,4,5,6], .E [-1,7,-1,-1,-1,-1] 0 [0,1,3,4,5,6], .D [-1,-1,3,-1,-1,-1] 144506880 20803962588364800 16271606572236204 [-589824,-589824,1818624,-737280,-737280,-737280], .E [-1,-1,-1,-5,-1,-1,-1] 0 [0,1,2,5,6,7], .E [-1,3,-1,-5,-1,-1,-1] 0 [0,1,3,5,6,7], .E [-1,-1,3,-5,-1,-1,-1] 0 [0,1,2,5,6,7], .E [-1,-1,-5,3,-1,-1,-1] 0 [0,1,2,5,6,7], .E [-1,-5,-1,3,-1,-1,-1] 0 [0,1,3,5,6,7], .E [-1,-1,-1,3,-1,-1,-1] 0 [0,1,2,5,6,7], .E [-1,3,-1,3,-1,-1,-1] 0 [0,1,3,5,6,7], .E [-1,-1,3,3,-1,-1,-1] 0 [0,1,2,5,6,7], .E [-1,-1,-1,7,-1,-1,-1] 0 [0,1,2,5,6,7], .D [-1,-1,-1,-1,3,-1,-1] 2034892800 4123176657223680000 3322570522063043640 [-8847360,-8847360,-8847360,-8847360,25067520,-11059200,-11059200], .E [-1,-1,-1,-1,-1,-5,-1,-1] 0 [0,1,2,3,7,8], .E [-1,3,-1,-1,-1,-5,-1,-1] 0 [0,1,3,5,7,8], .E [-1,-1,3,-1,-1,-5,-1,-1] 0 [0,1,2,4,7,8], .E [-1,3,3,-1,-1,-5,-1,-1] 0 [0,1,4,5,7,8], .E [-1,-1,-1,3,-1,-5,-1,-1] 0 [0,1,2,3,7,8], .E [-1,3,-1,3,-1,-5,-1,-1] 0 [0,1,3,5,7,8], .E [-1,-1,-1,-1,3,-5,-1,-1] 0 [0,1,2,3,7,8], .E [-1,-1,3,-1,3,-5,-1,-1] 0 [0,1,2,4,7,8]]
def c15_17 : List Instr := [.E [-1,-1,-1,3,3,-5,-1,-1] 0 [0,1,2,3,7,8], .E [-1,-1,-1,-1,-5,3,-1,-1] 0 [0,1,2,3,7,8], .E [-1,-1,3,-1,-5,3,-1,-1] 0 [0,1,2,4,7,8], .E [-1,-1,-1,3,-5,3,-1,-1] 0 [0,1,2,3,7,8], .E [-1,-1,-1,-5,-1,3,-1,-1] 0 [0,1,2,3,7,8], .E [-1,3,-1,-5,-1,3,-1,-1] 0 [0,1,3,5,7,8], .E [-1,-1,-5,-1,-1,3,-1,-1] 0 [0,1,2,4,7,8], .E [-1,3,-5,-1,-1,3,-1,-1] 0 [0,1,4,5,7,8], .E [-1,-5,-1,-1,-1,3,-1,-1] 0 [0,1,3,5,7,8], .E [-1,-1,-1,-1,-1,3,-1,-1] 0 [0,1,2,3,7,8], .E [-1,3,-1,-1,-1,3,-1,-1] 0 [0,1,3,5,7,8], .E [-1,-5,3,-1,-1,3,-1,-1] 0 [0,1,4,5,7,8], .E [-1,-1,3,-1,-1,3,-1,-1] 0 [0,1,2,4,7,8], .E [-1,3,3,-1,-1,3,-1,-1] 0 [0,1,4,5,7,8], .E [-1,-5,-1,3,-1,3,-1,-1] 0 [0,1,3,5,7,8], .E [-1,-1,-1,3,-1,3,-1,-1] 0 [0,1,2,3,7,8], .E [-1,3,-1,3,-1,3,-1,-1] 0 [0,1,3,5,7,8], .E [-1,-1,-1,-5,3,3,-1,-1] 0 [0,1,2,3,7,8], .E [-1,-1,-5,-1,3,3,-1,-1] 0 [0,1,2,4,7,8], .E [-1,-1,-1,-1,3,3,-1,-1] 0 [0,1,2,3,7,8], .E [-1,-1,3,-1,3,3,-1,-1] 0 [0,1,2,4,7,8], .E [-1,-1,-1,3,3,3,-1,-1] 0 [0,1,2,3,7,8], .D [-1,-1,-1,-1,-1,-1,3,-1] 28532736000 810154312335360000000 672240296504951640969 [-132710400,-132710400,-132710400,-132710400,-132710400,-132710400,342835200,-165888000], .E [-1,-1,-1,-1,-1,-1,-1,-5,-1] 0 [0,1,2,3,4,9], .E [-1,3,-1,-1,-1,-1,-1,-5,-1] 0 [0,1,3,4,7,9], .E [-1,-1,3,-1,-1,-1,-1,-5,-1] 0 [0,1,2,4,6,9], .E [-1,3,3,-1,-1,-1,-1,-5,-1] 0 [0,1,4,6,7,9], .E [-1,-1,-1,3,-1,-1,-1,-5,-1] 0 [0,1,2,3,5,9], .E [-1,3,-1,3,-1,-1,-1,-5,-1] 0 [0,1,3,5,7,9], .E [-1,-1,3,3,-1,-1,-1,-5,-1] 0 [0,1,2,5,6,9], .E [-1,-1,-1,-1,3,-1,-1,-5,-1] 0 [0,1,2,3,4,9], .E [-1,3,-1,-1,3,-1,-1,-5,-1] 0 [0,1,3,4,7,9], .E [-1,-1,3,-1,3,-1,-1,-5,-1] 0 [0,1,2,4,6,9], .E [-1,-1,-1,-1,-1,3,-1,-5,-1] 0 [0,1,2,3,4,9], .E [-1,3,-1,-1,-1,3,-1,-5,-1] 0 [0,1,3,4,7,9], .E [-1,-1,-1,3,-1,3,-1,-5,-1] 0 [0,1,2,3,5,9], .E [-1,-1,-1,-1,3,3,-1,-5,-1] 0 [0,1,2,3,4,9], .E [-1,-1,-1,-1,-1,-1,3,-5,-1] 0 [0,1,2,3,4,9], .E [-1,-1,3,-1,-1,-1,3,-5,-1] 0 [0,1,2,4,6,9], .E [-1,-1,-1,3,-1,-1,3,-5,-1] 0 [0,1,2,3,5,9], .E [-1,-1,-1,-1,3,-1,3,-5,-1] 0 [0,1,2,3,4,9], .E [-1,-1,-1,-1,-1,3,3,-5,-1] 0 [0,1,2,3,4,9], .E [-1,-1,-1,-1,-1,-1,-5,3,-1] 0 [0,1,2,3,4,9], .E [-1,-1,3,-1,-1,-1,-5,3,-1] 0 [0,1,2,4,6,9], .E [-1,-1,-1,3,-1,-1,-5,3,-1] 0 [0,1,2,3,5,9], .E [-1,-1,-1,-1,3,-1,-5,3,-1] 0 [0,1,2,3,4,9], .E [-1,-1,-1,-1,-1,3,-5,3,-1] 0 [0,1,2,3,4,9], .E [-1,-1,-1,-1,-1,-5,-1,3,-1] 0 [0,1,2,3,4,9], .E [-1,3,-1,-1,-1,-5,-1,3,-1] 0 [0,1,3,4,7,9], .E [-1,-1,-1,3,-1,-5,-1,3,-1] 0 [0,1,2,3,5,9], .E [-1,-1,-1,-1,3,-5,-1,3,-1] 0 [0,1,2,3,4,9], .E [-1,-1,-1,-1,-5,-1,-1,3,-1] 0 [0,1,2,3,4,9], .E [-1,3,-1,-1,-5,-1,-1,3,-1] 0 [0,1,3,4,7,9], .E [-1,-1,3,-1,-5,-1,-1,3,-1] 0 [0,1,2,4,6,9], .E [-1,-1,-1,-5,-1,-1,-1,3,-1] 0 [0,1,2,3,5,9], .E [-1,3,-1,-5,-1,-1,-1,3,-1] 0 [0,1,3,5,7,9], .E [-1,-1,3,-5,-1,-1,-1,3,-1] 0 [0,1,2,5,6,9], .E [-1,-1,-5,-1,-1,-1,-1,3,-1] 0 [0,1,2,4,6,9], .E [-1,3,-5,-1,-1,-1,-1,3,-1] 0 [0,1,4,6,7,9], .E [-1,-5,-1,-1,-1,-1,-1,3,-1] 0 [0,1,3,4,7,9], .E [-1,-1,-1,-1,-1,-1,-1,3,-1] 0 [0,1,2,3,4,9], .E [-1,3,-1,-1,-1,-1,-1,3,-1] 0 [0,1,3,4,7,9], .E [-1,-5,3,-1,-1,-1,-1,3,-1] 0 [0,1,4,6,7,9], .E [-1,-1,3,-1,-1,-1,-1,3,-1] 0 [0,1,2,4,6,9], .E [-1,3,3,-1,-1,-1,-1,3,-1] 0 [0,1,4,6,7,9], .E [-1,-1,-5,3,-1,-1,-1,3,-1] 0 [0,1,2,5,6,9], .E [-1,-5,-1,3,-1,-1,-1,3,-1] 0 [0,1,3,5,7,9], .E [-1,-1,-1,3,-1,-1,-1,3,-1] 0 [0,1,2,3,5,9], .E [-1,3,-1,3,-1,-1,-1,3,-1] 0 [0,1,3,5,7,9], .E [-1,-1,3,3,-1,-1,-1,3,-1] 0 [0,1,2,5,6,9], .E [-1,3,3,3,-1,-1,-1,3,-1] 0 [0,1,5,6,7,9], .E [-1,-1,-5,-1,3,-1,-1,3,-1] 0 [0,1,2,4,6,9], .E [-1,-5,-1,-1,3,-1,-1,3,-1] 0 [0,1,3,4,7,9], .E [-1,-1,-1,-1,3,-1,-1,3,-1] 0 [0,1,2,3,4,9], .E [-1,3,-1,-1,3,-1,-1,3,-1] 0 [0,1,3,4,7,9], .E [-1,-1,3,-1,3,-1,-1,3,-1] 0 [0,1,2,4,6,9], .E [-1,3,3,-1,3,-1,-1,3,-1] 0 [0,1,4,6,7,9], .E [-1,-1,-1,-1,-5,3,-1,3,-1] 0 [0,1,2,3,4,9], .E [-1,-1,-1,-5,-1,3,-1,3,-1] 0 [0,1,2,3,5,9], .E [-1,-5,-1,-1,-1,3,-1,3,-1] 0 [0,1,3,4,7,9], .E [-1,-1,-1,-1,-1,3,-1,3,-1] 0 [0,1,2,3,4,9], .E [-1,3,-1,-1,-1,3,-1,3,-1] 0 [0,1,3,4,7,9], .E [-1,-1,-1,3,-1,3,-1,3,-1] 0 [0,1,2,3,5,9], .E [-1,3,-1,3,-1,3,-1,3,-1] 0 [0,1,3,5,7,9], .E [-1,-1,-1,-1,3,3,-1,3,-1] 0 [0,1,2,3,4,9], .E [-1,3,-1,-1,3,3,-1,3,-1] 0 [0,1,3,4,7,9], .E [-1,-1,-1,-1,-1,-5,3,3,-1] 0 [0,1,2,3,4,9], .E [-1,-1,-1,-1,-5,-1,3,3,-1] 0 [0,1,2,3,4,9], .E [-1,-1,-1,-5,-1,-1,3,3,-1] 0 [0,1,2,3,5,9], .E [-1,-1,-5,-1,-1,-1,3,3,-1] 0 [0,1,2,4,6,9], .E [-1,-1,-1,-1,-1,-1,3,3,-1] 0 [0,1,2,3,4,9], .E [-1,-1,3,-1,-1,-1,3,3,-1] 0 [0,1,2,4,6,9], .E [-1,-1,-1,3,-1,-1,3,3,-1] 0 [0,1,2,3,5,9], .E [-1,-1,3,3,-1,-1,3,3,-1] 0 [0,1,2,5,6,9], .E [-1,-1,-1,-1,3,-1,3,3,-1] 0 [0,1,2,3,4,9], .E [-1,-1,3,-1,3,-1,3,3,-1] 0 [0,1,2,4,6,9], .E [-1,-1,-1,-1,-1,3,3,3,-1] 0 [0,1,2,3,4,9], .E [-1,-1,-1,3,-1,3,3,3,-1] 0 [0,1,2,3,5,9], .E [-1,-1,-1,-1,3,3,3,3,-1] 0 [0,1,2,3,4,9], .D [-1,-1,-1,-1,-1,-1,-1,-1,3] 398131200000 155401686746136576000000 142362632290317804403392 [-1990656000,-1990656000,-1990656000,-1990656000,-1990656000,-1990656000,-1990656000,-1990656000,4644864000]]
def c15_18 : List Instr := [.E [-1,-1,-1,-1,-1,-1,-1,-1,-1,3] 0 [0,1,2,3,4,5], .E [-1,3,-1,-1,-1,-1,-1,-1,-1,3] 0 [0,1,3,4,5,9], .E [-1,-1,3,-1,-1,-1,-1,-1,-1,3] 0 [0,1,2,4,5,8], .E [-1,-1,-1,3,-1,-1,-1,-1,-1,3] 0 [0,1,2,3,5,7], .E [-1,-1,-1,-1,3,-1,-1,-1,-1,3] 0 [0,1,2,3,4,6], .E [-1,-1,-1,-1,-1,3,-1,-1,-1,3] 0 [0,1,2,3,4,5], .E [-1,-1,-1,-1,-1,-1,3,-1,-1,3] 0 [0,1,2,3,4,5], .E [-1,-1,-1,-1,-1,-1,-1,3,-1,3] 0 [0,1,2,3,4,5], .E [-1,-1,-1,-1,-1,-1,-1,-1,3,3] 0 [0,1,2,3,4,5], .D [-1,-1,-1,-1,3,3,-1,-1,-1,-1] 5446434816000 29581481423205826560000000 27401794507744170690077733 [-23887872000,-23887872000,-23887872000,-23887872000,55738368000,55738368000,-23887872000,-23887872000,-23887872000,-23887872000], .E [-1,-1,-1,-1,-1,3,3,-1,-1,-1,-1] 0 [0,1,2,3,4,5], .E [-1,3,-1,-1,-1,3,3,-1,-1,-1,-1] 0 [0,1,3,4,5,11], .E [-1,-1,3,-1,-1,3,3,-1,-1,-1,-1] 0 [0,1,2,4,5,10], .E [-1,-1,-1,3,-1,3,3,-1,-1,-1,-1] 0 [0,1,2,3,5,9], .E [-1,-1,-1,-1,3,3,3,-1,-1,-1,-1] 0 [0,1,2,3,4,8], .E [-1,-1,-1,-1,-1,3,3,3,-1,-1,-1] 0 [0,1,2,3,4,5], .E [-1,-1,-1,-1,-1,3,3,-1,3,-1,-1] 0 [0,1,2,3,4,5], .E [-1,-1,-1,-1,-1,3,3,-1,-1,3,-1] 0 [0,1,2,3,4,5], .E [-1,-1,-1,-1,-1,3,3,-1,-1,-1,3] 0 [0,1,2,3,4,5], .D [-1,-1,-1,-1,3,-1,-1,3,-1,-1,-1] 74300837068800 5503575455824597619834880000 5145546112130222025382887198 [-286654464000,-343985356800,-343985356800,-343985356800,745301606400,-286654464000,-286654464000,745301606400,-343985356800,-343985356800,-343985356800], .E [-1,-1,-1,-1,-1,3,-1,-1,3,-1,-1,-1] 0 [0,1,2,3,4,5], .D [-1,-1,-1,-1,3,-1,-1,-1,-1,3,-1,-1] 1010491384135680 1017559644203402804908051660800 957981526063419062300442624000 [-4127824281600,-4127824281600,-4953389137920,-4953389137920,9906778275840,-4127824281600,-4127824281600,-4127824281600,-4127824281600,9906778275840,-4953389137920,-4953389137920], .E [-1,-1,-1,-1,-1,3,-1,-1,-1,-1,3,-1,-1] 0 [0,1,2,3,4,5], .D [-1,-1,-1,-1,3,-1,-1,-1,-1,-1,-1,3,-1] 13695130288521216 186823950675744754981118284922880 176575154884009401563217584455680 [-59440669655040,-59440669655040,-59440669655040,-71328803586048,130769473241088,-59440669655040,-59440669655040,-59440669655040,-59440669655040,-59440669655040,-59440669655040,130769473241088,-71328803586048], .P, .E [-1,-1,-1,3,-1,-1,-1,-1,-1,-1,-1,-1,3] 0 [0,1,2,3,5,4,6,7,8,9,10,11,13,12], .F 13552472681349120 13028999138069594, .D [-1,-1,3,-1,-1,-1,-1,3,3,-1,-1,-1,-1] 13552472681349120 183316196457810246978643584614400 176575154884009401563217584455680 [-49533891379200,-49533891379200,118881339310080,-59440669655040,-59440669655040,-49533891379200,-49533891379200,118881339310080,118881339310080,-49533891379200,-49533891379200,-59440669655040,-59440669655040], .P, .E [-1,3,-1,-1,-1,-1,3,-1,-1,3,-1,-1,-1] 0 [0,1,3,2,4,5,6,8,7,10,9,11,12,13], .E [3,-1,-1,-1,-1,3,-1,-1,-1,-1,3,-1,-1] 0 [0,2,3,1,4,5,7,8,6,11,9,10,12,13], .F 13092798169350144 13486433732505452, .P, .E [-1,-1,-1,3,-1,-1,-1,-1,-1,-1,3,-1] 0 [0,1,2,3,5,4,6,7,8,9,11,10,12], .E [-1,-1,3,-1,-1,-1,-1,-1,-1,-1,-1,3] 0 [0,1,2,4,5,3,6,7,8,9,12,10,11], .F 998933476147200 966743496634630, .D [-1,3,-1,-1,-1,-1,3,3,-1,-1,-1,-1] 998933476147200 996164196437551935746211840000 967364248631064256245894655496 [-3439853568000,8943619276800,-4127824281600,-4127824281600,-4127824281600,-3439853568000,8943619276800,8943619276800,-3439853568000,-4127824281600,-4127824281600,-4127824281600], .D [-1,3,-1,-1,-1,-1,3,-1,-1,3,-1,-1,-1] 13407173266636800 177735975790659307445503918080000 174555504419649816904814768947200 [-41278242816000,118330962739200,-41278242816000,-57789539942400,-57789539942400,-57789539942400,118330962739200,-41278242816000,-41278242816000,118330962739200,-57789539942400,-57789539942400,-57789539942400], .P, .D [3,-1,3,-1,-1,-1,-1,3,3,-1,-1,-1,-1] 13275082889625600 174569187803297894395249950720000 174555504419649816904814768947200 [107323431321600,-41278242816000,107323431321600,-49533891379200,-49533891379200,-49533891379200,-41278242816000,107323431321600,107323431321600,-41278242816000,-49533891379200,-49533891379200,-49533891379200], .P, .P, .E [3,-1,-1,-1,-1,3,-1,-1,3,-1,-1,-1] 0 [0,2,1,3,4,5,7,6,9,8,10,11,12], .P, .E [-1,-1,-1,3,-1,-1,-1,-1,3,-1,-1] 0 [0,1,2,3,5,4,6,7,9,8,10,11], .E [-1,-1,3,-1,-1,-1,-1,-1,-1,3,-1] 0 [0,1,2,4,5,3,6,7,10,8,9,11], .E [-1,3,-1,-1,-1,-1,-1,-1,-1,-1,3] 0 [0,1,3,4,5,2,6,7,11,8,9,10], .F 73383542784000 71439414725824, .D [3,-1,-1,-1,-1,3,3,-1,-1,-1,-1] 73383542784000 5320722458653954670592000000 5320722458653954670592000001 [668860416000,-286654464000,-286654464000,-286654464000,-286654464000,668860416000,668860416000,-286654464000,-286654464000,-286654464000,-286654464000], .P, .P, .E [-1,-1,-1,3,-1,-1,3,-1,-1,-1] 0 [0,1,2,3,5,4,7,6,8,9,10], .E [-1,-1,3,-1,-1,-1,-1,3,-1,-1] 0 [0,1,2,4,5,3,8,6,7,9,10], .E [-1,3,-1,-1,-1,-1,-1,-1,3,-1] 0 [0,1,3,4,5,2,9,6,7,8,10], .E [3,-1,-1,-1,-1,-1,-1,-1,-1,3] 0 [0,2,3,4,5,1,10,6,7,8,9], .F 5181014016000 6093162546183, .P, .F 391761100800 358102633463, .D [-1,-1,-1,3,3,-1,-1,-1,-1] 391761100800 153111556625667194880000 141633970280484083994461 [-1592524800,-1592524800,-1592524800,4114022400,4114022400,-1592524800,-1592524800,-1592524800,-1990656000], .E [-1,-1,-1,-1,3,3,-1,-1,-1,-1] 10 [0,1,2,3,4,10], .E [-1,3,-1,-1,3,3,-1,-1,-1,-1] 10 [0,1,3,4,9,10], .E [-1,-1,3,-1,3,3,-1,-1,-1,-1] 10 [0,1,2,4,8,10], .E [-1,-1,-1,3,3,3,-1,-1,-1,-1] 10 [0,1,2,3,7,10], .E [-1,-1,-1,-1,3,3,3,-1,-1,-1] 10 [0,1,2,3,4,10], .E [-1,-1,-1,-1,3,3,-1,3,-1,-1] 10 [0,1,2,3,4,10], .E [-1,-1,-1,-1,3,3,-1,-1,3,-1] 10 [0,1,2,3,4,10], .E [-1,-1,-1,-1,3,-1,-1,-1,-1,3] 0 [0,1,2,3,4,7,8,9,6,10], .E [-1,-1,-1,-1,-1,3,-1,-1,-1,3] 0 [0,1,2,3,4,7,8,9,5,10], .D [-1,-1,-1,3,-1,-1,3,-1,-1,-1] 5366171566080 28720068684162072890572800 26848465243990704577021160 [-19110297600,-22932357120,-22932357120,55419863040,-19110297600,-19110297600,55419863040,-22932357120,-22932357120,-28665446400], .E [-1,-1,-1,-1,3,-1,-1,3,-1,-1,-1] 10 [0,1,2,3,4,11], .E [-1,-1,-1,-1,3,-1,-1,-1,-1,-1,3] 0 [0,1,2,3,4,9,10,6,8,11], .E [-1,-1,-1,-1,-1,-1,-1,3,-1,-1,3] 0 [0,1,2,3,4,9,10,6,5,11], .D [-1,-1,-1,3,-1,-1,-1,-1,3,-1,-1] 73310159241216 5358676367043382826772725760 5053635445096755458260630884 [-275188285440,-275188285440,-330225942528,743008370688,-275188285440,-275188285440,-275188285440,-275188285440,743008370688,-330225942528,-412782428160], .E [-1,-1,-1,-1,3,-1,-1,-1,-1,3,-1,-1] 10 [0,1,2,3,4,12], .E [-1,-1,-1,-1,3,-1,-1,-1,-1,-1,-1,3] 0 [0,1,2,3,4,11,7,6,10,12], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,3] 0 [0,1,2,3,4,11,7,6,5,12], .D [-1,-1,-1,3,-1,-1,-1,-1,-1,-1,3,-1] 998603250204672 983075678483176376519501021184 953962559761335732266861793368 [-3962711310336,-3962711310336,-3962711310336,9906778275840,-3962711310336,-3962711310336,-3962711310336,-3962711310336,-3962711310336,-3962711310336,9906778275840,-5944066965504], .E [-1,-1,-1,-1,3,-1,-1,-1,-1,-1,-1,3,-1] 10 [0,1,2,3,4,13], .E [-1,-1,-1,-1,3,-1,-1,-1,-1,-1,-1,-1,3] 0 [0,1,2,3,4,8,7,6,12,13], .E [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] 0 [0,1,2,3,4,8,7,6,5,13], .D [-1,-1,-1,3,-1,-1,-1,3,3,-1,-1,-1,-1] 13409815074177024 179497521237480254785780312965120 174497800120668114486003259932672 [-47552535724032,-47552535724032,-47552535724032,118881339310080,-47552535724032,-47552535724032,-47552535724032,118881339310080,118881339310080,-47552535724032,-47552535724032,-47552535724032,-71328803586048], .P, .E [-1,-1,3,-1,-1,-1,3,-1,-1,3,-1,-1,-1] 0 [0,1,2,4,3,5,6,8,7,10,9,11,12,13], .E [-1,3,-1,-1,-1,3,-1,-1,-1,-1,3,-1,-1] 0 [0,1,3,4,2,5,7,8,6,11,9,10,12,13], .E [3,-1,-1,-1,3,-1,-1,-1,-1,-1,-1,3,-1] 0 [0,2,3,4,1,6,7,8,5,12,9,10,11,13], .P, .F 986715116273664 964587753082716, .D [-1,-1,3,-1,-1,-1,3,3,-1,-1,-1,-1] 986715116273664 972036412590043781274896695296 953310890349834520939209595063 [-3302259425280,-3302259425280,8916100448256,-3962711310336,-3302259425280,-3302259425280,8916100448256,8916100448256,-3302259425280,-3302259425280,-3962711310336,-4953389137920], .D [-1,-1,3,-1,-1,-1,3,-1,-1,3,-1,-1,-1] 13259232044384256 175499454020616625653977695911936 172420445357326827408788935409664 [-39627113103360,-46231631953920,118220887425024,-39627113103360,-55477958344704,-46231631953920,118220887425024,-39627113103360,-39627113103360,118220887425024,-46231631953920,-55477958344704,-69347447930880], .P, .E [-1,3,-1,-1,-1,3,-1,-1,-1,-1,3,-1,-1] 0 [0,1,3,2,4,5,7,6,8,9,11,10,12,13], .F 13124499859832832 13137296445483216, .P, .E [-1,3,-1,-1,-1,3,-1,-1,3,-1,-1,-1] 0 [0,1,3,2,4,5,7,6,9,8,10,11,12], .E [3,-1,-1,-1,3,-1,-1,-1,-1,3,-1,-1] 0 [0,2,3,1,4,6,7,5,10,8,9,11,12], .F 973506078572544 990941396710662, .P, .E [-1,-1,3,-1,-1,-1,-1,-1,-1,3,-1] 0 [0,1,2,4,3,5,6,7,8,10,9,11], .F 72374519070720 71225182317589, .D [-1,3,-1,-1,-1,3,3,-1,-1,-1,-1] 72374519070720 5230498151473672280761958400 5169825900145446491745388258 [-229323571200,665038356480,-275188285440,-275188285440,-229323571200,665038356480,665038356480,-229323571200,-275188285440,-275188285440,-343985356800]]
def c15_19 : List Instr := [.D [-1,3,-1,-1,-1,3,-1,-1,3,-1,-1,-1] 974716907028480 938789791487468667168148684800 938789791487468667168148684801 [-2751882854400,8851889848320,-2751882854400,-3852635996160,-3852635996160,8851889848320,-2751882854400,-2751882854400,8851889848320,-3852635996160,-3852635996160,-4815794995200], .P, .F 964259752181760 984419670154886, .P, .E [3,-1,-1,-1,3,-1,-1,3,-1,-1,-1] 0 [0,2,1,3,4,6,5,8,7,9,10,11], .F 71438878900224 74060518916556, .P, .E [-1,-1,3,-1,-1,-1,-1,3,-1,-1] 0 [0,1,2,4,3,5,6,8,7,9,10], .E [-1,3,-1,-1,-1,-1,-1,-1,3,-1] 0 [0,1,3,4,2,5,6,9,7,8,10], .F 5293552435200 5241955730833, .D [3,-1,-1,-1,3,3,-1,-1,-1,-1] 5293552435200 27670736845351346503680000 27670736845351346503680001 [49368268800,-19110297600,-19110297600,-19110297600,49368268800,49368268800,-19110297600,-19110297600,-19110297600,-23887872000], .P, .P, .E [-1,-1,3,-1,-1,3,-1,-1,-1] 0 [0,1,2,4,3,6,5,7,8,9], .E [-1,3,-1,-1,-1,-1,3,-1,-1] 0 [0,1,3,4,2,7,5,6,8,9], .E [3,-1,-1,-1,-1,-1,-1,3,-1] 0 [0,2,3,4,1,8,5,6,7,9], .F 381498163200 408932676420, .P, .E [-1,-1,-1,-1,-1,-1,-1,3] 0 [0,1,2,3,4,5,6,8,7], .F 28028436480 25588979100, .D [-1,-1,3,3,-1,-1,-1,-1] 28028436480 783970124960681164800 724674510902957665004 [-106168320,-106168320,300810240,300810240,-106168320,-106168320,-132710400,-132710400], .E [-1,-1,-1,3,3,-1,-1,-1,-1] 21 [0,1,2,3,8,9], .E [-1,3,-1,3,3,-1,-1,-1,-1] 21 [0,1,3,7,8,9], .E [-1,-1,3,3,3,-1,-1,-1,-1] 21 [0,1,2,6,8,9], .E [-1,-1,-1,3,3,3,-1,-1,-1] 21 [0,1,2,3,8,9], .E [-1,-1,-1,3,3,-1,3,-1,-1] 21 [0,1,2,3,8,9], .E [-1,-1,-1,3,-1,-1,-1,3,-1] 0 [0,1,2,3,6,7,5,8,9], .E [-1,-1,-1,-1,3,-1,-1,3,-1] 0 [0,1,2,3,6,7,4,8,9], .E [-1,-1,-1,3,-1,-1,-1,-1,3] 0 [0,1,2,3,6,7,5,9,8], .E [-1,-1,-1,-1,3,-1,-1,-1,3] 0 [0,1,2,3,6,7,4,9,8], .D [-1,-1,3,-1,-1,3,-1,-1,-1] 385263599616 148091469667106857943040 138453226485364901806080 [-1274019840,-1528823808,4076863488,-1274019840,-1274019840,4076863488,-1528823808,-1911029760,-1911029760], .E [-1,-1,-1,3,-1,-1,3,-1,-1,-1] 21 [0,1,2,3,9,10], .E [-1,-1,-1,3,-1,-1,-1,-1,3,-1] 0 [0,1,2,3,8,5,7,9,10], .E [-1,-1,-1,-1,-1,-1,3,-1,3,-1] 0 [0,1,2,3,8,5,4,9,10], .E [-1,-1,-1,3,-1,-1,-1,-1,-1,3] 0 [0,1,2,3,8,5,7,10,9], .E [-1,-1,-1,-1,-1,-1,3,-1,-1,3] 0 [0,1,2,3,8,5,4,10,9], .D [-1,-1,3,-1,-1,-1,-1,3,-1,-1] 5283615080448 27480391625863501675757568 27362366365013255545771350 [-18345885696,-18345885696,55037657088,-18345885696,-18345885696,-18345885696,-18345885696,55037657088,-27518828544,-27518828544], .D [-1,-1,3,-1,-1,3,3,-1,-1,-1,-1] 71328803586048 5080819073937429643162288128 5079873681640026966983464750 [-220150628352,-220150628352,660451885056,-220150628352,-220150628352,660451885056,660451885056,-220150628352,-220150628352,-330225942528,-330225942528], .D [-1,-1,3,-1,-1,3,-1,-1,3,-1,-1,-1] 961617944641536 923341158629013656305454284800 923341158629013656305454284801 [-2641807540224,-3082108796928,8806025134080,-2641807540224,-3082108796928,8806025134080,-2641807540224,-2641807540224,8806025134080,-3082108796928,-4623163195392,-4623163195392], .P, .E [-1,3,-1,-1,3,-1,-1,-1,-1,3,-1,-1] 0 [0,1,3,2,4,6,5,7,8,10,9,11,12], .D [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] 961617944641536 913542436129277184850784157696 913542436129277184850784157697 [-2641807540224,-3082108796928,-3082108796928,-2641807540224,-3082108796928,-3082108796928,-2641807540224,-2641807540224,-3082108796928,-3082108796928,13209037701120,13209037701120], .P, .P, .E [-1,3,-1,-1,3,-1,-1,3,-1,-1,-1] 0 [0,1,3,2,4,6,5,8,7,9,10,11], .E [3,-1,-1,3,-1,-1,-1,-1,3,-1,-1] 0 [0,2,3,1,5,6,4,9,7,8,10,11], .D [-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] 71328803586048 5024985897300754592138526720 5024985897300754592138526721 [-220150628352,-220150628352,-220150628352,-220150628352,-220150628352,-220150628352,-220150628352,-220150628352,-220150628352,990677827584,990677827584], .P, .P, .F 5210231537664 5223971509537, .P, .E [-1,3,-1,-1,-1,-1,3,-1,-1] 0 [0,1,3,2,4,5,7,6,8,9], .F 379657912320 383203144973, .P, .E [-1,3,-1,-1,3,-1,-1,-1] 0 [0,1,3,2,5,4,6,7,8], .E [3,-1,-1,-1,-1,3,-1,-1] 0 [0,2,3,1,6,4,5,7,8], .F 27603763200 28043772349, .P, .E [-1,-1,-1,-1,-1,3,-1] 0 [0,1,2,3,4,6,5,7], .E [-1,-1,-1,-1,-1,-1,3] 0 [0,1,2,3,4,7,5,6], .F 1995964416 1821994623, .D [-1,3,3,-1,-1,-1,-1] 1995964416 3976660054148382720 3676398817916542136 [-7077888,21823488,21823488,-7077888,-8847360,-8847360,-8847360], .E [-1,-1,3,3,-1,-1,-1,-1] 29 [0,1,2,6,7,8], .E [-1,3,3,3,-1,-1,-1,-1] 29 [0,1,5,6,7,8], .E [-1,-1,3,3,3,-1,-1,-1] 29 [0,1,2,6,7,8], .E [-1,-1,3,-1,-1,3,-1,-1] 0 [0,1,2,5,4,6,7,8], .E [-1,-1,-1,3,-1,3,-1,-1] 0 [0,1,2,5,3,6,7,8], .E [-1,-1,3,-1,-1,-1,3,-1] 0 [0,1,2,5,4,7,6,8], .E [-1,-1,-1,3,-1,-1,3,-1] 0 [0,1,2,5,3,7,6,8], .E [-1,-1,3,-1,-1,-1,-1,3] 0 [0,1,2,5,4,8,6,7], .E [-1,-1,-1,3,-1,-1,-1,3] 0 [0,1,2,5,3,8,6,7], .D [-1,3,-1,-1,3,-1,-1,-1] 27518828544 744560612260794335232 744560612260794335233 [-84934656,297271296,-84934656,-84934656,297271296,-127401984,-127401984,-127401984], .P, .F 27094155264 27929300339, .P, .E [3,-1,-1,3,-1,-1,-1] 0 [0,2,1,4,3,5,6,7], .F 1964113920 2039153584, .P, .E [-1,-1,-1,3,-1,-1] 0 [0,1,2,4,3,5,6], .E [-1,-1,-1,-1,3,-1] 0 [0,1,2,5,3,4,6], .E [-1,-1,-1,-1,-1,3] 0 [0,1,2,6,3,4,5], .F 141557760 129349204, .D [3,3,-1,-1,-1,-1] 141557760 19682357648818176 19682357648818177 [1572864,1572864,-589824,-589824,-589824,-589824], .P, .F 139198464 147964547, .P, .E [-1,3,-1,-1,-1] 0 [0,2,1,3,4,5], .E [-1,-1,3,-1,-1] 0 [0,3,1,2,4,5], .E [-1,-1,-1,3,-1] 0 [0,4,1,2,3,5], .E [-1,-1,-1,-1,3] 0 [0,5,1,2,3,4], .F 9830400 10717903, .P, .F 700416 506114, .D [3,-1,-1,-1] 700416 489223618560 363451701320 [9216,-3072,-3072,-3072], .E [-1,-5,-1,-1,-1] 0 [0,1,3,4,5], .E [-1,3,-1,-1,-1] 0 [0,1,3,4,5], .E [-1,7,-1,-1,-1] 0 [0,1,3,4,5], .D [-1,-1,3,-1,-1] 9953280 98762017996800 75441729613478 [-36864,-36864,129024,-46080,-46080], .E [-1,-1,-5,-5,-1,-1] 0 [0,1,2,5,6], .E [-1,-5,-1,-5,-1,-1] 0 [0,1,3,5,6]]
def c15_20 : List Instr := [.E [-1,-1,-1,-5,-1,-1] 0 [0,1,2,5,6], .E [-1,3,-1,-5,-1,-1] 0 [0,1,3,5,6], .E [-1,-1,3,-5,-1,-1] 0 [0,1,2,5,6], .E [-1,-1,-5,3,-1,-1] 0 [0,1,2,5,6], .E [-1,-5,-1,3,-1,-1] 0 [0,1,3,5,6], .E [-1,-1,-1,3,-1,-1] 0 [0,1,2,5,6], .E [-1,3,-1,3,-1,-1] 0 [0,1,3,5,6], .E [-1,-1,3,3,-1,-1] 0 [0,1,2,5,6], .E [-1,-1,-1,7,-1,-1] 0 [0,1,2,5,6], .D [-1,-1,-1,-1,3,-1] 141004800 19813556551680000 15560622261004718 [-552960,-552960,-552960,-552960,1797120,-691200], .E [-1,-1,-1,-1,-1,-5,-1] 0 [0,1,2,3,7], .E [-1,3,-1,-1,-1,-5,-1] 0 [0,1,3,5,7], .E [-1,-1,3,-1,-1,-5,-1] 0 [0,1,2,4,7], .E [-1,3,3,-1,-1,-5,-1] 0 [0,1,4,5,7], .E [-1,-1,-1,3,-1,-5,-1] 0 [0,1,2,3,7], .E [-1,3,-1,3,-1,-5,-1] 0 [0,1,3,5,7], .E [-1,-1,-1,-1,3,-5,-1] 0 [0,1,2,3,7], .E [-1,-1,3,-1,3,-5,-1] 0 [0,1,2,4,7], .E [-1,-1,-1,3,3,-5,-1] 0 [0,1,2,3,7], .E [-1,-1,-1,-1,-5,3,-1] 0 [0,1,2,3,7], .E [-1,-1,3,-1,-5,3,-1] 0 [0,1,2,4,7], .E [-1,-1,-1,3,-5,3,-1] 0 [0,1,2,3,7], .E [-1,-1,-1,-5,-1,3,-1] 0 [0,1,2,3,7], .E [-1,3,-1,-5,-1,3,-1] 0 [0,1,3,5,7], .E [-1,-1,-5,-1,-1,3,-1] 0 [0,1,2,4,7], .E [-1,3,-5,-1,-1,3,-1] 0 [0,1,4,5,7], .E [-1,-5,-1,-1,-1,3,-1] 0 [0,1,3,5,7], .E [-1,-1,-1,-1,-1,3,-1] 0 [0,1,2,3,7], .E [-1,3,-1,-1,-1,3,-1] 0 [0,1,3,5,7], .E [-1,-5,3,-1,-1,3,-1] 0 [0,1,4,5,7], .E [-1,-1,3,-1,-1,3,-1] 0 [0,1,2,4,7], .E [-1,3,3,-1,-1,3,-1] 0 [0,1,4,5,7], .E [-1,-5,-1,3,-1,3,-1] 0 [0,1,3,5,7], .E [-1,-1,-1,3,-1,3,-1] 0 [0,1,2,3,7], .E [-1,3,-1,3,-1,3,-1] 0 [0,1,3,5,7], .E [-1,-1,-1,-5,3,3,-1] 0 [0,1,2,3,7], .E [-1,-1,-5,-1,3,3,-1] 0 [0,1,2,4,7], .E [-1,-1,-1,-1,3,3,-1] 0 [0,1,2,3,7], .E [-1,-1,3,-1,3,3,-1] 0 [0,1,2,4,7], .E [-1,-1,-1,3,3,3,-1] 0 [0,1,2,3,7], .E [-1,-1,-1,-1,-1,7,-1] 0 [0,1,2,3,7], .D [-1,-1,-1,-1,-1,-1,3] 1990656000 3892263109263360000 3465759500560237789 [-8294400,-8294400,-8294400,-8294400,-8294400,-8294400,24883200], .E [-1,-1,-1,-1,-1,-1,-1,-5] 0 [0,1,2,3,4], .E [-1,-1,-1,-1,-1,-1,-1,3] 0 [0,1,2,3,4], .E [-1,3,-1,-1,-1,-1,-1,3] 0 [0,1,3,4,7], .E [-1,-1,3,-1,-1,-1,-1,3] 0 [0,1,2,4,6], .E [-1,3,3,-1,-1,-1,-1,3] 0 [0,1,4,6,7], .E [-1,-1,-1,3,-1,-1,-1,3] 0 [0,1,2,3,5], .E [-1,3,-1,3,-1,-1,-1,3] 0 [0,1,3,5,7], .E [-1,-1,3,3,-1,-1,-1,3] 0 [0,1,2,5,6], .E [-1,-1,-1,-1,3,-1,-1,3] 0 [0,1,2,3,4], .E [-1,3,-1,-1,3,-1,-1,3] 0 [0,1,3,4,7], .E [-1,-1,3,-1,3,-1,-1,3] 0 [0,1,2,4,6], .E [-1,-1,-1,-1,-1,3,-1,3] 0 [0,1,2,3,4], .E [-1,3,-1,-1,-1,3,-1,3] 0 [0,1,3,4,7], .E [-1,-1,-1,3,-1,3,-1,3] 0 [0,1,2,3,5], .E [-1,-1,-1,-1,3,3,-1,3] 0 [0,1,2,3,4], .E [-1,-1,-1,-1,-1,-1,3,3] 0 [0,1,2,3,4], .E [-1,-1,3,-1,-1,-1,3,3] 0 [0,1,2,4,6], .E [-1,-1,-1,3,-1,-1,3,3] 0 [0,1,2,3,5], .E [-1,-1,-1,-1,3,-1,3,3] 0 [0,1,2,3,4], .E [-1,-1,-1,-1,-1,3,3,3] 0 [0,1,2,3,4], .D [-1,-1,-1,3,3,-1,-1,-1] 27471052800 753232165868666880000 701627356247424785560 [-99532800,-99532800,-99532800,298598400,298598400,-99532800,-99532800,-99532800], .E [-1,-1,-1,-1,3,3,-1,-1,-1] 0 [0,1,2,3,4], .D [-1,-1,-1,3,-1,-1,3,-1,-1] 378383892480 142878555274084142284800 134473237423192471436783 [-1194393600,-1433272320,-1433272320,4060938240,-1194393600,-1194393600,4060938240,-1433272320,-1433272320], .E [-1,-1,-1,-1,3,-1,-1,3,-1,-1] 0 [0,1,2,3,4], .D [-1,-1,-1,3,-1,-1,-1,-1,3,-1] 5201058594816 26989670346830224860119040 25633625932147558962954240 [-17199267840,-17199267840,-20639121408,55037657088,-17199267840,-17199267840,-17199267840,-17199267840,55037657088,-20639121408], .E [-1,-1,-1,-1,3,-1,-1,-1,-1,3,-1] 0 [0,1,2,3,4], .D [-1,-1,-1,3,-1,-1,-1,-1,-1,-1,3] 71328803586048 5008301373813623180406816768 4986791270023665823216828416 [-247669456896,-247669456896,-247669456896,743008370688,-247669456896,-247669456896,-247669456896,-247669456896,-247669456896,-247669456896,743008370688], .D [-1,-1,-1,3,-1,-1,-1,3,3,-1,-1,-1] 962938848411648 925979276225096552466327011328 924537010058484907990990584416 [-2972033482752,-2972033482752,-2972033482752,8916100448256,-2972033482752,-2972033482752,-2972033482752,8916100448256,8916100448256,-2972033482752,-2972033482752,-2972033482752], .D [-1,-1,-1,3,-1,-1,-1,3,-1,-1,3,-1,-1] 12981842252660736 168278926160137738861669043404800 168265735830644253254360286363648 [-35664401793024,-41608468758528,-41608468758528,118881339310080,-35664401793024,-41608468758528,-41608468758528,118881339310080,-35664401793024,-35664401793024,118881339310080,-41608468758528,-41608468758528], .P, .E [-1,-1,3,-1,-1,-1,3,-1,-1,-1,-1,3,-1] 0 [0,1,2,4,3,5,6,8,7,9,10,12,11,13], .E [-1,3,-1,-1,-1,3,-1,-1,-1,-1,-1,-1,3] 0 [0,1,3,4,2,5,7,8,6,9,10,13,11,12], .P, .E [-1,-1,3,-1,-1,-1,3,-1,-1,3,-1,-1] 0 [0,1,2,4,3,5,6,8,7,10,9,11,12], .E [-1,3,-1,-1,-1,3,-1,-1,-1,-1,3,-1] 0 [0,1,3,4,2,5,7,8,6,11,9,10,12], .E [3,-1,-1,-1,3,-1,-1,-1,-1,-1,-1,3] 0 [0,2,3,4,1,6,7,8,5,12,9,10,11], .P, .F 70338125758464 70647995652785, .P, .E [-1,-1,3,-1,-1,-1,-1,-1,-1,3] 0 [0,1,2,4,3,5,6,7,8,10,9], .F 5125381816320 5190660781897, .P, .E [-1,-1,3,-1,-1,-1,-1,3,-1] 0 [0,1,2,4,3,5,6,8,7,9], .E [-1,3,-1,-1,-1,-1,-1,-1,3] 0 [0,1,3,4,2,5,6,9,7,8], .F 372650803200 380419868376, .P, .E [-1,-1,3,-1,-1,3,-1,-1] 0 [0,1,2,4,3,6,5,7,8], .E [-1,3,-1,-1,-1,-1,3,-1] 0 [0,1,3,4,2,7,5,6,8], .E [3,-1,-1,-1,-1,-1,-1,3] 0 [0,2,3,4,1,8,5,6,7], .F 26011238400 35108163093, .P, .F 1950842880 1800852773, .D [-1,-1,3,3,-1,-1,-1] 1950842880 3799447604350156800 3548503662859734618 [-6635520,-6635520,21565440,21565440,-6635520,-6635520,-8294400], .E [-1,-1,-1,3,3,-1,-1,-1] 7 [0,1,2,3,8], .E [-1,-1,-1,3,-1,-1,-1,3] 0 [0,1,2,3,6,7,5,8], .E [-1,-1,-1,-1,3,-1,-1,3] 0 [0,1,2,3,6,7,4,8], .D [-1,-1,3,-1,-1,3,-1,-1] 26945519616 724746294868542750720 684279507641147033985 [-79626240,-95551488,294617088,-79626240,-79626240,294617088,-95551488,-119439360], .E [-1,-1,-1,3,-1,-1,3,-1,-1] 7 [0,1,2,3,9]]
def c15_21 : List Instr := [.E [-1,-1,-1,3,-1,-1,-1,-1,3] 0 [0,1,2,3,8,5,7,9], .E [-1,-1,-1,-1,-1,-1,3,-1,3] 0 [0,1,2,3,8,5,4,9], .D [-1,-1,3,-1,-1,-1,-1,3,-1] 371504185344 135696171584529767596032 135696171584529767596033 [-1146617856,-1146617856,4013162496,-1146617856,-1146617856,-1146617856,-1146617856,4013162496,-1719926784], .P, .F 365771096064 379125396090, .P, .E [-1,3,-1,-1,-1,-1,3,-1] 0 [0,1,3,2,4,5,7,6,8], .F 26515537920 27715842590, .P, .E [-1,3,-1,-1,3,-1,-1] 0 [0,1,3,2,5,4,6,7], .E [3,-1,-1,-1,-1,3,-1] 0 [0,2,3,1,6,4,5,7], .F 1897758720 2184476062, .P, .E [-1,-1,-1,-1,-1,3] 0 [0,1,2,3,4,6,5], .F 138018816 127826346, .D [-1,3,3,-1,-1,-1] 138018816 19021014289612800 17826214703144332 [-442368,1548288,1548288,-442368,-552960,-552960], .E [-1,-1,3,3,-1,-1,-1] 11 [0,1,2,6,7], .E [-1,-1,3,-1,-1,3,-1] 0 [0,1,2,5,4,6,7], .E [-1,-1,-1,3,-1,3,-1] 0 [0,1,2,5,3,6,7], .E [-1,-1,3,-1,-1,-1,3] 0 [0,1,2,5,4,7,6], .E [-1,-1,-1,3,-1,-1,3] 0 [0,1,2,5,3,7,6], .D [-1,3,-1,-1,3,-1,-1] 1911029760 3587109681497112576 3587109681497112577 [-5308416,21233664,-5308416,-5308416,21233664,-7962624,-7962624], .P, .F 1879179264 2014594216, .P, .E [3,-1,-1,3,-1,-1] 0 [0,2,1,4,3,5,6], .F 135659520 146731902, .P, .E [-1,-1,-1,3,-1] 0 [0,1,2,4,3,5], .E [-1,-1,-1,-1,3] 0 [0,1,2,5,3,4], .F 9732096 9051990, .D [3,3,-1,-1,-1] 9732096 92952487526400 92952487526401 [110592,110592,-36864,-36864,-36864], .P, .F 9560064 10628068, .P, .E [-1,3,-1,-1] 0 [0,2,1,3,4], .E [-1,-1,3,-1] 0 [0,3,1,2,4], .E [-1,-1,-1,3] 0 [0,4,1,2,3], .F 671744 768725, .P, .F 47616 33973, .D [3,-1,-1] 47616 2261975040 1656015841 [640,-192,-192], .E [-1,-5,-1,-1] 0 [0,1,3,4], .E [-1,3,-1,-1] 0 [0,1,3,4], .E [-1,7,-1,-1] 0 [0,1,3,4], .D [-1,-1,3,-1] 679680 460770508800 346181950640 [-2304,-2304,9024,-2880], .E [-1,-1,-5,-5,-1] 0 [0,1,2,5], .E [-1,-5,-1,-5,-1] 0 [0,1,3,5], .E [-1,-1,-1,-5,-1] 0 [0,1,2,5], .E [-1,3,-1,-5,-1] 0 [0,1,3,5], .E [-1,-1,3,-5,-1] 0 [0,1,2,5], .E [-1,-1,-5,3,-1] 0 [0,1,2,5], .E [-1,-5,-1,3,-1] 0 [0,1,3,5], .E [-1,-1,-1,3,-1] 0 [0,1,2,5], .E [-1,3,-1,3,-1] 0 [0,1,3,5], .E [-1,-1,3,3,-1] 0 [0,1,2,5], .E [-1,-1,-1,7,-1] 0 [0,1,2,5], .D [-1,-1,-1,-1,3] 9676800 92205062553600 79607389786221 [-34560,-34560,-34560,-34560,126720], .E [-1,-1,-1,-1,-1,-5] 0 [0,1,2,3], .E [-1,3,-1,-1,-1,-5] 0 [0,1,3,5], .E [-1,-1,3,-1,-1,-5] 0 [0,1,2,4], .E [-1,-1,-1,3,-1,-5] 0 [0,1,2,3], .E [-1,-1,-1,-1,3,-5] 0 [0,1,2,3], .E [-1,-1,-1,-1,-5,3] 0 [0,1,2,3], .E [-1,-1,-1,-5,-1,3] 0 [0,1,2,3], .E [-1,-1,-5,-1,-1,3] 0 [0,1,2,4], .E [-1,-5,-1,-1,-1,3] 0 [0,1,3,5], .E [-1,-1,-1,-1,-1,3] 0 [0,1,2,3], .E [-1,3,-1,-1,-1,3] 0 [0,1,3,5], .E [-1,-1,3,-1,-1,3] 0 [0,1,2,4], .E [-1,3,3,-1,-1,3] 0 [0,1,4,5], .E [-1,-1,-1,3,-1,3] 0 [0,1,2,3], .E [-1,3,-1,3,-1,3] 0 [0,1,3,5], .E [-1,-1,-1,-1,3,3] 0 [0,1,2,3], .E [-1,-1,3,-1,3,3] 0 [0,1,2,4], .E [-1,-1,-1,3,3,3] 0 [0,1,2,3], .F 134369280 126430304, .D [-1,-1,3,3,-1,-1] 134369280 18030336462028800 17152373093836019 [-414720,-414720,1520640,1520640,-414720,-414720], .E [-1,-1,-1,3,3,-1,-1] 0 [0,1,2,3], .D [-1,-1,3,-1,-1,3,-1] 1863254016 3466579854281932800 3332130902203132665 [-4976640,-5971968,20901888,-4976640,-4976640,20901888,-5971968], .E [-1,-1,-1,3,-1,-1,3,-1] 0 [0,1,2,3], .D [-1,-1,3,-1,-1,-1,-1,3] 25798901760 653750739452848766976 653750739452848766977 [-71663616,-71663616,286654464,-71663616,-71663616,-71663616,-71663616,286654464], .P, .F 25368920064 27429475086, .P, .E [-1,3,-1,-1,-1,-1,3] 0 [0,1,3,2,4,5,7,6], .F 1831403520 1999901469, .P, .E [-1,3,-1,-1,3,-1] 0 [0,1,3,2,5,4,6], .E [3,-1,-1,-1,-1,3] 0 [0,2,3,1,6,4,5], .F 126812160 200892583, .P, .F 9455616 8952184, .D [-1,3,3,-1,-1] 9455616 89298598625280 85486761377409 [-27648,108288,108288,-27648,-34560], .E [-1,-1,3,3,-1,-1] 4 [0,1,2,6], .E [-1,-1,3,-1,-1,3] 0 [0,1,2,5,4,6], .E [-1,-1,-1,3,-1,3] 0 [0,1,2,5,3,6], .D [-1,3,-1,-1,3,-1] 131383296 16940590851686400 16940590851686401 [-331776,1492992,-331776,-331776,1492992,-497664], .P, .F 129060864 145063801]
def c15_22 : List Instr := [.P, .E [3,-1,-1,3,-1] 0 [0,2,1,4,3,5], .F 9191424 11552932, .P, .E [-1,-1,-1,3] 0 [0,1,2,4,3], .F 663552 632669, .D [3,3,-1,-1] 663552 431807791104 431807791105 [7680,7680,-2304,-2304], .P, .F 651264 762703, .P, .E [-1,3,-1] 0 [0,2,1,3], .E [-1,-1,3] 0 [0,3,1,2], .F 45568 55101, .P, .F 3216 2279, .D [3,-1] 3216 10321920 7490043 [44,-12], .E [-1,-5,-1] 0 [0,1,3], .E [-1,3,-1] 0 [0,1,3], .E [-1,7,-1] 0 [0,1,3], .D [-1,-1,3] 46080 2094465024 1767123907 [-144,-144,624], .E [-1,-1,-1,-5] 0 [0,1,2], .E [-1,3,-1,-5] 0 [0,1,3], .E [-1,-1,3,-5] 0 [0,1,2], .E [-1,-1,-5,3] 0 [0,1,2], .E [-1,-5,-1,3] 0 [0,1,3], .E [-1,-1,-1,3] 0 [0,1,2], .E [-1,3,-1,3] 0 [0,1,3], .E [-1,-1,3,3] 0 [0,1,2], .F 642816 626117, .D [-1,3,3,-1] 642816 412782428160 406266464356 [-1728,7488,7488,-1728], .D [-1,3,-1,-1,3] 8957952 78696969928704 78696969928705 [-20736,103680,-20736,-20736,103680], .P, .P, .E [3,-1,-1,3] 0 [0,2,1,4,3], .P, .F 44928 44176, .D [3,3,-1] 44928 1978380288 1978380289 [528,528,-144], .P, .P, .E [-1,3] 0 [0,2,1], .F 3072 3948, .P, .F 216 153, .D [3] 216 46080 38272 [3], .E [-1,-5] 0 [0,1], .E [-1,3] 0 [0,1], .F 3024 3083, .P, .F 200 416, .P, .P]
def c15 : List Instr := c15_0 ++ (c15_1 ++ (c15_2 ++ (c15_3 ++ (c15_4 ++ (c15_5 ++ (c15_6 ++ (c15_7 ++ (c15_8 ++ (c15_9 ++ (c15_10 ++ (c15_11 ++ (c15_12 ++ (c15_13 ++ (c15_14 ++ (c15_15 ++ (c15_16 ++ (c15_17 ++ (c15_18 ++ (c15_19 ++ (c15_20 ++ (c15_21 ++ (c15_22))))))))))))))))))))))
set_option maxRecDepth 100000 in
theorem run15 : run 15 174741870792933376 [-13, -9, -5, -1, 3, 7, 11] c15 [] [⟨[], 1, .leaf 15⟩] = true := by decide +kernel

end GramCert

theorem OMA.solution : OMA.R_oeis_a013588_R1_H1_R1.H2 := by
  intro n hn
  rcases hn with rfl | rfl | rfl
  · refine ⟨55, 56, by norm_num, ?_, GramCert.att8, by norm_num⟩
    exact GramCert.not_det (n := 8) (t := 55) (by decide) (by norm_num) (S := [-7, -3, 1, 5]) (by decide) GramCert.run9
  · refine ⟨319, 320, by norm_num, ?_, GramCert.att10, by norm_num⟩
    exact GramCert.not_det (n := 10) (t := 319) (by decide) (by norm_num) (S := [-9, -5, -1, 3, 7]) (by decide) GramCert.run11
  · refine ⟨25514, 25515, by norm_num, ?_, GramCert.att14, by norm_num⟩
    exact GramCert.not_det (n := 14) (t := 25514) (by decide) (by norm_num) (S := [-13, -9, -5, -1, 3, 7, 11]) (by decide) GramCert.run15
