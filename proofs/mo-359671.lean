import OMAStatements.S_mo_359671

/-!
# Disproof of MathOverflow 359671

Following Ilya Kazachkov (arXiv:2611.37215), we construct a fixed finitely generated free
subgroup `H ≤ GL₁₀(ℤ) ↪ GL₁₀(ℤ[t, t⁻¹])` with an undecidable membership problem.

Architecture (purely algebraic, self-contained):
1. Faithfully embed the pentagon RAAG `G(C₅)` via the Davis–Januszkiewicz right-angled
   Coxeter group `W(Δ)` into `GL₁₀(ℤ)` using explicit integer reflections, with an
   elementary ping-pong invariant proving normal forms, left-descent recovery, and
   Britton's lemma for `G(C₅) = ⟨P, e | [e, a] = [e, d] = 1⟩`.
2. Purely algebraic Kazachkov realization: construct the vertex set `V(Y)`, an explicit
   flat `F_{2r+1}`-cocycle on `V(Y)`, and extend the partial `P`-action to a total
   `P`-action on `V̂`. Deduce freeness of `U ≅ F_{2r+1}`, double-coset equivalence
   `U b^n L = U b^m L ↔ n ~_R m`, `U_t ∩ L = {1}`, freeness of `H = ⟨U_t, e⟩ ≅ F_{2r+2}`,
   and `b^(n-t) e b^-(n-t) ∈ H ↔ n ~_R t`.
3. Compile Mathlib's `PartrecToTM2` halting problem into a 5-counter machine and thence
   into finitely many progression rules with pairwise disjoint source progressions and sink `t`.
4. Embed `GL₁₀(ℤ) ↪ GL₁₀(ℤ[t, t⁻¹])` via constant Laurent polynomials, prove computability
   of the matrix term-list encoding for `b^(n(m)-t) e b^-(n(m)-t)`, and refute `main`.
-/

namespace MO359671Disproof

/-! ## Part 1: Pentagon RAAG `G(C₅)` embedded faithfully in `GL₁₀(ℤ)` -/

/-- Vertices of the pentagon `C₅`: `0=a, 1=b, 2=c, 3=d, 4=e`. -/
abbrev Gen5 := Fin 5

/-- Adjacency in the pentagon `0-1-2-3-4-0`. -/
def adj5 (u v : Gen5) : Bool :=
  decide ((u.val + 1) % 5 = v.val ∨ (v.val + 1) % 5 = u.val)

lemma adj5_irrefl (u : Gen5) : adj5 u u = false := by
  fin_cases u <;> rfl

lemma adj5_symm (u v : Gen5) : adj5 u v = adj5 v u := by
  fin_cases u <;> fin_cases v <;> rfl

/-- Generators of the Davis–Januszkiewicz RACG `W(Δ)`: two copies `(v, false), (v, true)` per vertex. -/
abbrev Idx := Gen5 × Bool

/-- Commutation graph `Δ`: `(u, b₁)` commutes with `(v, b₂)` iff `u ~ v` in `C₅`. -/
def adj10 (x y : Idx) : Bool := adj5 x.1 y.1

lemma adj10_irrefl (x : Idx) : adj10 x x = false := adj5_irrefl x.1
lemma adj10_symm (x y : Idx) : adj10 x y = adj10 y x := adj5_symm x.1 y.1

/-- Explicit integer reflection matrix `R_i ∈ GL(Idx, ℤ)` for `i ∈ Δ`. -/
def reflMat (i : Idx) : Matrix Idx Idx ℤ := fun j k =>
  if j = i then (if k = i then -1 else 0)
  else if k = j then 1
  else if k = i ∧ adj10 i j = false then 2
  else 0

lemma reflMat_mulVec_apply (i : Idx) (x : Idx → ℤ) (j : Idx) :
    (reflMat i).mulVec x j =
      if j = i then -x i
      else if adj10 i j = false then x j + 2 * x i
      else x j := by
  classical
  simp only [Matrix.mulVec, dotProduct, reflMat]
  by_cases hji : j = i
  · subst hji
    simp [Finset.sum_ite_eq']
  · simp only [if_neg hji]
    by_cases hadj : adj10 i j = false
    · have hfn : (fun k : Idx =>
          (if k = j then (1 : ℤ) else if k = i ∧ adj10 i j = false then 2 else 0) * x k) =
          fun k : Idx => (if k = j then x j else 0) + (if k = i then 2 * x i else 0) := by
        funext k
        by_cases hkj : k = j
        · subst hkj; simp [hji]
        · by_cases hki : k = i
          · subst hki; simp [hkj, hadj]
          · simp [hkj, hki]
      rw [hfn, Finset.sum_add_distrib]
      simp [hadj]
    · have hfn : (fun k : Idx =>
          (if k = j then (1 : ℤ) else if k = i ∧ adj10 i j = false then 2 else 0) * x k) =
          fun k : Idx => if k = j then x j else 0 := by
        funext k
        by_cases hkj : k = j
        · subst hkj; simp
        · simp [hkj, hadj]
      rw [hfn]
      simp [hadj]

lemma mat_eq_of_mulVec_eq {A B : Matrix Idx Idx ℤ}
    (h : ∀ x : Idx → ℤ, A.mulVec x = B.mulVec x) : A = B := by
  ext j k
  have hk := congrFun (h (Pi.single k 1)) j
  simpa [Matrix.mulVec_single] using hk

lemma reflMat_sq (i : Idx) : reflMat i * reflMat i = 1 := by
  apply mat_eq_of_mulVec_eq
  intro x
  funext j
  rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec, reflMat_mulVec_apply]
  by_cases hji : j = i
  · subst hji; simp [reflMat_mulVec_apply]
  · simp only [if_neg hji]
    by_cases hadj : adj10 i j = false
    · simp [reflMat_mulVec_apply, hji, hadj]
    · simp [hadj, reflMat_mulVec_apply, hji]

lemma reflMat_comm {i j : Idx} (h : adj10 i j = true) :
    reflMat i * reflMat j = reflMat j * reflMat i := by
  have hij : i ≠ j := by
    intro heq; subst heq; rw [adj10_irrefl] at h; cases h
  have hji : adj10 j i = true := by rw [adj10_symm]; exact h
  apply mat_eq_of_mulVec_eq
  intro x
  funext k
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  by_cases hki : k = i
  · subst hki
    simp [reflMat_mulVec_apply, hij, hji]
  · by_cases hkj : k = j
    · subst hkj
      simp [reflMat_mulVec_apply, hij.symm, h]
    · simp only [reflMat_mulVec_apply, if_neg hki, if_neg hkj, if_neg hij, if_neg hij.symm,
        show adj10 i j ≠ false by simp [h], show adj10 j i ≠ false by simp [hji]]
      by_cases hik : adj10 i k = false <;> by_cases hjk : adj10 j k = false
      · simp [hik, hjk]; ring
      · simp [hik, hjk]
      · simp [hik, hjk]
      · simp [hik, hjk]

/-- Each reflection as an element of `GL Idx ℤ`. -/
def reflGL (i : Idx) : Matrix.GeneralLinearGroup Idx ℤ :=
  ⟨reflMat i, reflMat i, reflMat_sq i, reflMat_sq i⟩

lemma reflGL_sq (i : Idx) : reflGL i * reflGL i = 1 := by
  ext j k; exact congrFun (congrFun (reflMat_sq i) j) k

lemma reflGL_inv (i : Idx) : (reflGL i)⁻¹ = reflGL i := by
  rw [inv_eq_iff_mul_eq_one]; exact reflGL_sq i

lemma reflGL_comm {i j : Idx} (h : adj10 i j = true) :
    reflGL i * reflGL j = reflGL j * reflGL i := by
  ext r c; exact congrFun (congrFun (reflMat_comm h) r) c

/-- Left-descent predicate for RACG words. -/
def CanMoveLeft (i : Idx) : List Idx → Prop
  | [] => False
  | j :: w => j = i ∨ (adj10 i j = true ∧ CanMoveLeft i w)

/-- A RACG word is reduced iff no letter can cancel with a subsequent equal letter via commuting swaps. -/
def RACGReduced : List Idx → Prop
  | [] => True
  | i :: w => ¬ CanMoveLeft i w ∧ RACGReduced w

lemma canMoveLeft_clique {w : List Idx} {a b : Idx}
    (ha : CanMoveLeft a w) (hb : CanMoveLeft b w) (hab : a ≠ b) :
    adj10 a b = true := by
  induction w with
  | nil => cases ha
  | cons i u ih =>
    rcases ha with rfl | ⟨hia, ha'⟩
    · rcases hb with rfl | ⟨hib, _⟩
      · exact (hab rfl).elim
      · rw [adj10_symm]; exact hib
    · rcases hb with rfl | ⟨hib, hb'⟩
      · exact hia
      · exact ih ha' hb'

/-- Base vector `x₀ = (1, 1, ..., 1) : Idx → ℤ`. -/
def x0 : Idx → ℤ := fun _ => 1

/-- Evaluate a RACG word on `x0`. -/
def evalRACGVec : List Idx → (Idx → ℤ)
  | [] => x0
  | i :: w => (reflMat i).mulVec (evalRACGVec w)

/-- Evaluate a RACG word as an element of `GL Idx ℤ`. -/
def evalRACG : List Idx → Matrix.GeneralLinearGroup Idx ℤ
  | [] => 1
  | i :: w => reflGL i * evalRACG w

lemma evalRACG_mulVec (w : List Idx) :
    (evalRACG w).val.mulVec x0 = evalRACGVec w := by
  induction w with
  | nil => simp [evalRACG, evalRACGVec]
  | cons i u ih =>
    simp only [evalRACG, evalRACGVec, Units.val_mul, ← ih]
    exact (Matrix.mulVec_mulVec x0 (reflMat i) (evalRACG u).val).symm

/-- The 12-line ping-pong invariant for RACG reduced words. -/
theorem racg_invariant (w : List Idx) (hw : RACGReduced w) :
    (∀ j, CanMoveLeft j w → evalRACGVec w j < 0) ∧
    (∀ j, ¬ CanMoveLeft j w → 0 < evalRACGVec w j) ∧
    (∀ a b, CanMoveLeft a w → adj10 a b = false → a ≠ b →
      0 < evalRACGVec w a + evalRACGVec w b) := by
  induction w with
  | nil =>
    refine ⟨fun j h => h.elim, fun j _ => by simp [evalRACGVec, x0], fun a _ ha => ha.elim⟩
  | cons i u ih =>
    obtain ⟨hni, hru⟩ := hw
    obtain ⟨hneg, hpos, hsum⟩ := ih hru
    have hxi : 0 < evalRACGVec u i := hpos i hni
    have hy_neg_i : evalRACGVec (i :: u) i = -evalRACGVec u i := by
      simp [evalRACGVec, reflMat_mulVec_apply]
    have hy_nonadj : ∀ j, j ≠ i → adj10 i j = false →
        evalRACGVec u i < evalRACGVec (i :: u) j := by
      intro j hji hadj
      have heq : evalRACGVec (i :: u) j = evalRACGVec u j + 2 * evalRACGVec u i := by
        simp [evalRACGVec, reflMat_mulVec_apply, hji, hadj]
      rw [heq]
      by_cases hju : CanMoveLeft j u
      · have hs := hsum j i hju (by rw [adj10_symm]; exact hadj) hji
        linarith
      · have hjpos := hpos j hju
        linarith
    refine ⟨?_, ?_, ?_⟩
    · intro j hj
      rcases hj with rfl | ⟨hji, hju⟩
      · linarith
      · have hne : j ≠ i := by intro h; subst h; rw [adj10_irrefl] at hji; cases hji
        have heq : evalRACGVec (i :: u) j = evalRACGVec u j := by
          simp [evalRACGVec, reflMat_mulVec_apply, hne, show adj10 i j ≠ false by rw [adj10_symm]; simp [hji]]
        rw [heq]; exact hneg j hju
    · intro j hnj
      have hne : j ≠ i := by intro h; subst h; exact hnj (Or.inl rfl)
      by_cases hadj : adj10 i j = false
      · have := hy_nonadj j hne hadj; linarith
      · have hadjT : adj10 j i = true := by
          rw [adj10_symm]; cases h : adj10 i j <;> simp_all
        have hnju : ¬ CanMoveLeft j u := fun hju => hnj (Or.inr ⟨hadjT, hju⟩)
        have heq : evalRACGVec (i :: u) j = evalRACGVec u j := by
          simp [evalRACGVec, reflMat_mulVec_apply, hne, hadj]
        rw [heq]; exact hpos j hnju
    · intro a b ha hab hne
      rcases ha with rfl | ⟨hia, hau⟩
      · have := hy_nonadj b hne.symm hab
        linarith
      · have hbi : b ≠ i := by
          intro h; subst h; rw [hia] at hab; cases hab
        have hai : a ≠ i := by
          intro h; subst h; rw [adj10_irrefl] at hia; cases hia
        have hya : evalRACGVec (i :: u) a = evalRACGVec u a := by
          simp [evalRACGVec, reflMat_mulVec_apply, hai, show adj10 i a ≠ false by rw [adj10_symm]; simp [hia]]
        have hs := hsum a b hau hab hne
        by_cases hib : adj10 i b = false
        · have hyb : evalRACGVec (i :: u) b = evalRACGVec u b + 2 * evalRACGVec u i := by
            simp [evalRACGVec, reflMat_mulVec_apply, hbi, hib]
          linarith
        · have hyb : evalRACGVec (i :: u) b = evalRACGVec u b := by
            simp [evalRACGVec, reflMat_mulVec_apply, hbi, hib]
          linarith

/-! ### Pentagon RAAG `G(C₅)` inside `GL Idx ℤ` -/

/-- A signed RAAG letter `(v, true) = v`, `(v, false) = v⁻¹`. -/
abbrev RLetter := Gen5 × Bool

def invL (l : RLetter) : RLetter := (l.1, !l.2)

@[simp] lemma invL_invL (l : RLetter) : invL (invL l) = l := by
  cases l; simp [invL]

/-- Standard generator `g_v = s_v t_v ∈ GL Idx ℤ`. -/
def genGL (v : Gen5) : Matrix.GeneralLinearGroup Idx ℤ :=
  reflGL (v, false) * reflGL (v, true)

def evalLetter (l : RLetter) : Matrix.GeneralLinearGroup Idx ℤ :=
  if l.2 then genGL l.1 else (genGL l.1)⁻¹

lemma evalLetter_inv (l : RLetter) : evalLetter (invL l) = (evalLetter l)⁻¹ := by
  rcases l with ⟨v, _ | _⟩ <;> simp [evalLetter, invL]

lemma genGL_comm {u v : Gen5} (h : adj5 u v = true) :
    genGL u * genGL v = genGL v * genGL u := by
  have h1 : reflGL (u, false) * reflGL (v, false) = reflGL (v, false) * reflGL (u, false) := reflGL_comm h
  have h2 : reflGL (u, false) * reflGL (v, true) = reflGL (v, true) * reflGL (u, false) := reflGL_comm h
  have h3 : reflGL (u, true) * reflGL (v, false) = reflGL (v, false) * reflGL (u, true) := reflGL_comm h
  have h4 : reflGL (u, true) * reflGL (v, true) = reflGL (v, true) * reflGL (u, true) := reflGL_comm h
  calc genGL u * genGL v
      = reflGL (u, false) * (reflGL (u, true) * reflGL (v, false)) * reflGL (v, true) := by simp [genGL, mul_assoc]
    _ = (reflGL (u, false) * reflGL (v, false)) * (reflGL (u, true) * reflGL (v, true)) := by rw [h3]; simp [mul_assoc]
    _ = reflGL (v, false) * (reflGL (u, false) * reflGL (v, true)) * reflGL (u, true) := by rw [h1, h4]; simp [mul_assoc]
    _ = genGL v * genGL u := by rw [h2]; simp [genGL, mul_assoc]

lemma evalLetter_comm {l m : RLetter} (h : adj5 l.1 m.1 = true) :
    evalLetter l * evalLetter m = evalLetter m * evalLetter l := by
  rcases l with ⟨u, _ | _⟩ <;> rcases m with ⟨v, _ | _⟩
  · have hc : genGL u * genGL v = genGL v * genGL u := genGL_comm h
    simp only [evalLetter, Bool.false_eq_true, ↓reduceIte]
    rw [← mul_inv_rev, ← mul_inv_rev, hc]
  · have hc : genGL u * genGL v = genGL v * genGL u := genGL_comm h
    simp only [evalLetter, Bool.false_eq_true, ↓reduceIte]
    exact (inv_mul_eq_iff_eq_mul (G := Matrix.GeneralLinearGroup Idx ℤ)).mpr
      (by rw [← mul_assoc, hc, mul_assoc, mul_inv_cancel, mul_one])
  · have hc : genGL u * genGL v = genGL v * genGL u := genGL_comm h
    simp only [evalLetter, Bool.false_eq_true, ↓reduceIte]
    exact ((inv_mul_eq_iff_eq_mul (G := Matrix.GeneralLinearGroup Idx ℤ)).mpr
      (by rw [← mul_assoc, ← hc, mul_assoc, mul_inv_cancel, mul_one])).symm
  · exact genGL_comm h

def evalRAAG : List RLetter → Matrix.GeneralLinearGroup Idx ℤ
  | [] => 1
  | l :: w => evalLetter l * evalRAAG w

lemma evalRAAG_append (w₁ w₂ : List RLetter) :
    evalRAAG (w₁ ++ w₂) = evalRAAG w₁ * evalRAAG w₂ := by
  induction w₁ with
  | nil => simp [evalRAAG]
  | cons l u ih => simp [evalRAAG, ih, mul_assoc]

/-- Expand a RAAG word to a RACG word of double length. -/
def expand : List RLetter → List Idx
  | [] => []
  | (v, b) :: w => (v, !b) :: (v, b) :: expand w

lemma evalRACG_expand (w : List RLetter) :
    evalRACG (expand w) = evalRAAG w := by
  induction w with
  | nil => rfl
  | cons l u ih =>
    rcases l with ⟨v, _ | _⟩
    · simp only [expand, evalRACG, evalRAAG, evalLetter, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
        ih, genGL, mul_inv_rev, reflGL_inv, mul_assoc]
    · simp only [expand, evalRACG, evalRAAG, evalLetter, Bool.not_true, ↓reduceIte, ih, genGL,
        mul_assoc]

/-- Left-descent predicate for RAAG words. -/
def RAAGCanMoveLeft (l : RLetter) : List RLetter → Prop
  | [] => False
  | m :: w => m = l ∨ (adj5 l.1 m.1 = true ∧ RAAGCanMoveLeft l w)

def instDecidableRAAGCanMoveLeft (l : RLetter) : ∀ w : List RLetter, Decidable (RAAGCanMoveLeft l w)
  | [] => isFalse (by simp [RAAGCanMoveLeft])
  | m :: w =>
    haveI : Decidable (RAAGCanMoveLeft l w) := instDecidableRAAGCanMoveLeft l w
    if h1 : m = l then isTrue (Or.inl h1)
    else if h2 : adj5 l.1 m.1 = true then
      if h3 : RAAGCanMoveLeft l w then isTrue (Or.inr ⟨h2, h3⟩)
      else isFalse (by rintro (rfl | ⟨_, hc⟩); exact h1 rfl; exact h3 hc)
    else isFalse (by rintro (rfl | ⟨ha, _⟩); exact h1 rfl; exact h2 ha)

instance (l : RLetter) (w : List RLetter) : Decidable (RAAGCanMoveLeft l w) :=
  instDecidableRAAGCanMoveLeft l w

def RAAGReduced : List RLetter → Prop
  | [] => True
  | l :: w => ¬ RAAGCanMoveLeft (invL l) w ∧ RAAGReduced w

lemma canMoveLeft_expand (v : Gen5) (d : Bool) (w : List RLetter) :
    CanMoveLeft (v, d) (expand w) ↔ RAAGCanMoveLeft (v, !d) w := by
  induction w with
  | nil => simp [expand, CanMoveLeft, RAAGCanMoveLeft]
  | cons l u ih =>
    rcases l with ⟨u0, b⟩
    simp only [expand, CanMoveLeft, RAAGCanMoveLeft, adj10]
    constructor
    · rintro (heq | ⟨h1, heq2 | ⟨_, h2⟩⟩)
      · cases heq; left; simp
      · cases heq2; rw [adj5_irrefl] at h1; cases h1
      · right; exact ⟨h1, ih.mp h2⟩
    · rintro (heq | ⟨h1, h2⟩)
      · cases heq; left; simp
      · right; exact ⟨h1, Or.inr ⟨h1, ih.mpr h2⟩⟩

lemma racgReduced_expand {w : List RLetter} (hw : RAAGReduced w) :
    RACGReduced (expand w) := by
  induction w with
  | nil => trivial
  | cons l u ih =>
    rcases l with ⟨v, b⟩
    obtain ⟨hn, hru⟩ := hw
    refine ⟨?_, ?_, ih hru⟩
    · rintro (heq | ⟨hadj, _⟩)
      · cases b <;> simp at heq
      · rw [adj10, adj5_irrefl] at hadj; cases hadj
    · rw [canMoveLeft_expand]
      exact hn

theorem raag_reduced_canMoveLeft_iff {w : List RLetter} (hw : RAAGReduced w) (l : RLetter) :
    RAAGCanMoveLeft l w ↔ (evalRAAG w).val.mulVec x0 (l.1, !l.2) < 0 := by
  have hinv := racg_invariant (expand w) (racgReduced_expand hw)
  rw [← evalRACG_expand, evalRACG_mulVec]
  have hcm : CanMoveLeft (l.1, !l.2) (expand w) ↔ RAAGCanMoveLeft l w := by
    simpa [Bool.not_not] using canMoveLeft_expand l.1 (!l.2) w
  constructor
  · intro h; exact hinv.1 _ (hcm.mpr h)
  · intro hlt
    by_contra hnot
    have hpos := hinv.2.1 _ (fun hc => hnot (hcm.mp hc))
    linarith

theorem raag_reduced_eq_one {w : List RLetter} (hw : RAAGReduced w) (h1 : evalRAAG w = 1) :
    w = [] := by
  cases w with
  | nil => rfl
  | cons l u =>
    have hlt := (raag_reduced_canMoveLeft_iff hw l).mp (Or.inl rfl)
    rw [h1] at hlt
    simp [x0] at hlt

/-- Remove the first occurrence of `m` that can commute to the left. -/
def removeLeft (m : RLetter) : List RLetter → List RLetter
  | [] => []
  | x :: w => if x = m then w else x :: removeLeft m w

lemma removeLeft_perm {m : RLetter} {w : List RLetter} (h : RAAGCanMoveLeft m w) :
    w.Perm (m :: removeLeft m w) := by
  induction w with
  | nil => cases h
  | cons x u ih =>
    by_cases hxm : x = m
    · subst hxm; simp [removeLeft]
    · rcases h with rfl | ⟨_, hu⟩
      · exact (hxm rfl).elim
      · simp only [removeLeft, if_neg hxm]
        exact ((ih hu).cons x).trans (List.Perm.swap m x _)

lemma removeLeft_eval {m : RLetter} {w : List RLetter} (h : RAAGCanMoveLeft m w) :
    evalRAAG w = evalLetter m * evalRAAG (removeLeft m w) := by
  induction w with
  | nil => cases h
  | cons x u ih =>
    by_cases hxm : x = m
    · subst hxm; simp [removeLeft, evalRAAG]
    · rcases h with rfl | ⟨hadj, hu⟩
      · exact (hxm rfl).elim
      · simp only [removeLeft, if_neg hxm, evalRAAG]
        rw [ih hu, ← mul_assoc, evalLetter_comm (by rw [adj5_symm]; exact hadj), mul_assoc]

lemma canMoveLeft_removeLeft {m l : RLetter} {w : List RLetter}
    (hm : RAAGCanMoveLeft m w) (hlm : adj5 l.1 m.1 = true)
    (hl : RAAGCanMoveLeft l (removeLeft m w)) :
    RAAGCanMoveLeft l w := by
  induction w with
  | nil => cases hm
  | cons x u ih =>
    by_cases hxm : x = m
    · subst hxm
      simp only [removeLeft] at hl
      exact Or.inr ⟨hlm, hl⟩
    · rcases hm with rfl | ⟨_, hu⟩
      · exact (hxm rfl).elim
      · simp only [removeLeft, if_neg hxm, RAAGCanMoveLeft] at hl ⊢
        rcases hl with rfl | ⟨hlx, hlu⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hlx, ih hu hlu⟩

lemma removeLeft_reduced {m : RLetter} {w : List RLetter}
    (hm : RAAGCanMoveLeft m w) (hw : RAAGReduced w) :
    RAAGReduced (removeLeft m w) := by
  induction w with
  | nil => cases hm
  | cons x u ih =>
    obtain ⟨hnx, hru⟩ := hw
    by_cases hxm : x = m
    · subst hxm; simp [removeLeft, hru]
    · rcases hm with rfl | ⟨hmx, hu⟩
      · exact (hxm rfl).elim
      · simp only [removeLeft, if_neg hxm]
        refine ⟨fun h => hnx (canMoveLeft_removeLeft hu ?_ h), ih hu hru⟩
        rw [invL, adj5_symm]; exact hmx

/-- Computable reduction of a RAAG word. -/
def reduceRAAG : List RLetter → List RLetter
  | [] => []
  | l :: w =>
    let r := reduceRAAG w
    if RAAGCanMoveLeft (invL l) r then removeLeft (invL l) r else l :: r

lemma reduceRAAG_reduced (w : List RLetter) : RAAGReduced (reduceRAAG w) := by
  induction w with
  | nil => trivial
  | cons l u ih =>
    simp only [reduceRAAG]
    split_ifs with h
    · exact removeLeft_reduced h ih
    · exact ⟨h, ih⟩

lemma reduceRAAG_eval (w : List RLetter) : evalRAAG (reduceRAAG w) = evalRAAG w := by
  induction w with
  | nil => rfl
  | cons l u ih =>
    simp only [reduceRAAG, evalRAAG]
    split_ifs with h
    · have h1 := removeLeft_eval h
      rw [← ih, h1, evalLetter_inv, ← mul_assoc, mul_inv_cancel, one_mul]
    · simp [evalRAAG, ih]

lemma reduceRAAG_sublist (w : List RLetter) : (reduceRAAG w).Sublist w := by
  induction w with
  | nil => exact List.Sublist.slnil
  | cons l u ih =>
    simp only [reduceRAAG]
    split_ifs with h
    · have hsub : ∀ (m : RLetter) (r : List RLetter), (removeLeft m r).Sublist r := by
        intro m r
        induction r with
        | nil => exact List.Sublist.slnil
        | cons x xs ihs =>
          simp only [removeLeft]
          split_ifs
          · exact List.sublist_cons_self x xs
          · exact ihs.cons_cons x
      exact ((hsub (invL l) (reduceRAAG u)).trans ih).trans (List.sublist_cons_self l u)
    · exact ih.cons_cons l

lemma reduceRAAG_length_le (w : List RLetter) : (reduceRAAG w).length ≤ w.length :=
  (reduceRAAG_sublist w).length_le

lemma removeLeft_length {m : RLetter} {w : List RLetter} (h : RAAGCanMoveLeft m w) :
    (removeLeft m w).length + 1 = w.length := by
  have hp := (removeLeft_perm h).length_eq
  simp only [List.length_cons] at hp
  omega

lemma reduceRAAG_length_mod2 (w : List RLetter) : (reduceRAAG w).length % 2 = w.length % 2 := by
  induction w with
  | nil => rfl
  | cons l u ih =>
    simp only [reduceRAAG, List.length_cons]
    split_ifs with h
    · have hl := removeLeft_length h
      omega
    · simp only [List.length_cons]; omega

lemma raag_perm_of_eval_eq :
    ∀ {w₁ w₂ : List RLetter}, RAAGReduced w₁ → RAAGReduced w₂ →
      evalRAAG w₁ = evalRAAG w₂ → w₁.Perm w₂ := by
  intro w₁
  induction w₁ with
  | nil =>
    intro w₂ _ hw₂ heq
    have h2 := raag_reduced_eq_one hw₂ heq.symm
    subst h2; exact List.Perm.refl []
  | cons l u ih =>
    intro w₂ hw₁ hw₂ heq
    have hl₁ : RAAGCanMoveLeft l (l :: u) := Or.inl rfl
    have hl₂ : RAAGCanMoveLeft l w₂ := by
      rw [raag_reduced_canMoveLeft_iff hw₂, ← heq, ← raag_reduced_canMoveLeft_iff hw₁]
      exact hl₁
    have hw₂' : RAAGReduced (removeLeft l w₂) := removeLeft_reduced hl₂ hw₂
    have heq' : evalRAAG u = evalRAAG (removeLeft l w₂) := by
      have h1 := removeLeft_eval hl₂
      rw [evalRAAG, h1] at heq
      exact mul_left_cancel heq
    have hperm := ih hw₁.2 hw₂' heq'
    exact (hperm.cons l).trans (removeLeft_perm hl₂).symm

lemma raag_reduced_of_min_length {w : List RLetter}
    (hmin : ∀ w', evalRAAG w' = evalRAAG w → w.length ≤ w'.length) :
    RAAGReduced w := by
  by_contra hnr
  have hsub := reduceRAAG_sublist w
  have hle := hmin (reduceRAAG w) (reduceRAAG_eval w)
  have heq : reduceRAAG w = w := hsub.eq_of_length (le_antisymm hsub.length_le hle)
  exact hnr (heq ▸ reduceRAAG_reduced w)

/-- The pentagon RAAG `G(C₅)` as a subgroup of `GL Idx ℤ`. -/
def G5 : Subgroup (Matrix.GeneralLinearGroup Idx ℤ) :=
  Subgroup.closure (Set.range genGL)

/-- Subgroup generated by any subset `S : Gen5 → Prop` of generators. -/
def subG (S : Gen5 → Prop) : Subgroup (Matrix.GeneralLinearGroup Idx ℤ) :=
  Subgroup.closure {g | ∃ v : Gen5, S v ∧ g = genGL v}

lemma evalRAAG_mem_subG {S : Gen5 → Prop} {w : List RLetter}
    (hw : ∀ l ∈ w, S l.1) : evalRAAG w ∈ subG S := by
  induction w with
  | nil => exact one_mem _
  | cons l u ih =>
    simp only [evalRAAG]
    refine mul_mem ?_ (ih fun m hm => hw m (List.mem_cons_of_mem l hm))
    have hv : genGL l.1 ∈ subG S := Subgroup.subset_closure ⟨l.1, hw l List.mem_cons_self, rfl⟩
    rcases l with ⟨v, _ | _⟩
    · simp only [evalLetter, Bool.false_eq_true, ↓reduceIte]; exact inv_mem hv
    · simp only [evalLetter, ↓reduceIte]; exact hv

lemma evalRAAG_invRev (wx : List RLetter) :
    evalRAAG (wx.map invL).reverse = (evalRAAG wx)⁻¹ := by
  induction wx with
  | nil => simp [evalRAAG]
  | cons a u ih =>
    simp only [List.map_cons, List.reverse_cons, evalRAAG_append, evalRAAG, mul_one,
      mul_inv_rev, ih, evalLetter_inv]

lemma mem_subG_iff_exists_word {S : Gen5 → Prop} {g : Matrix.GeneralLinearGroup Idx ℤ} :
    g ∈ subG S ↔ ∃ w : List RLetter, (∀ l ∈ w, S l.1) ∧ evalRAAG w = g := by
  constructor
  · intro hg
    refine Subgroup.closure_induction (p := fun x _ => ∃ w : List RLetter, (∀ l ∈ w, S l.1) ∧ evalRAAG w = x)
      ?_ ?_ ?_ ?_ hg
    · rintro _ ⟨v, hv, rfl⟩
      exact ⟨[(v, true)], by simp [hv], by simp [evalRAAG, evalLetter]⟩
    · exact ⟨[], by simp, rfl⟩
    · rintro x y _ _ ⟨wx, hwx, rfl⟩ ⟨wy, hwy, rfl⟩
      exact ⟨wx ++ wy, by intro l hl; rcases List.mem_append.mp hl with h | h <;> [exact hwx l h; exact hwy l h],
        evalRAAG_append wx wy⟩
    · rintro x _ ⟨wx, hwx, rfl⟩
      refine ⟨(wx.map invL).reverse, ?_, evalRAAG_invRev wx⟩
      intro l hl
      rw [List.mem_reverse, List.mem_map] at hl
      rcases hl with ⟨m, hm, rfl⟩
      exact hwx m hm
  · rintro ⟨w, hw, rfl⟩
    exact evalRAAG_mem_subG hw

lemma mem_subG_iff_reduced {S : Gen5 → Prop} {w : List RLetter} (hw : RAAGReduced w) :
    evalRAAG w ∈ subG S ↔ ∀ l ∈ w, S l.1 := by
  constructor
  · intro hmem
    obtain ⟨w0, hw0, heq⟩ := mem_subG_iff_exists_word.mp hmem
    have hperm := raag_perm_of_eval_eq hw (reduceRAAG_reduced w0) (by rw [reduceRAAG_eval, heq])
    intro l hl
    exact hw0 l ((reduceRAAG_sublist w0).subset (hperm.subset hl))
  · exact evalRAAG_mem_subG

/-- Path RAAG `P = ⟨a, b, c, d⟩` (`v ≠ 4`), subgroup `L = ⟨a, d⟩`, and generator links. -/
def inP (v : Gen5) : Prop := v ≠ 4
def inL (v : Gen5) : Prop := v = 0 ∨ v = 3
def inLk (u v : Gen5) : Prop := adj5 u v = true ∧ v ≠ 4

abbrev Pgrp := subG inP
abbrev Lgrp := subG inL
abbrev LkGrp (u : Gen5) := subG (inLk u)

lemma genGL_mem_P {v : Gen5} (hv : v ≠ 4) : genGL v ∈ Pgrp :=
  Subgroup.subset_closure ⟨v, hv, rfl⟩

lemma L_le_P : Lgrp ≤ Pgrp := by
  apply Subgroup.closure_mono
  rintro _ ⟨v, hv, rfl⟩
  refine ⟨v, ?_, rfl⟩
  rcases hv with rfl | rfl <;> simp [inP]

lemma Lk_le_P (u : Gen5) : LkGrp u ≤ Pgrp := by
  apply Subgroup.closure_mono
  rintro _ ⟨v, hv, rfl⟩
  exact ⟨v, hv.2, rfl⟩

lemma evalLetter_comm_list {l : RLetter} {w : List RLetter}
    (hw : ∀ m ∈ w, adj5 l.1 m.1 = true) : evalLetter l * evalRAAG w = evalRAAG w * evalLetter l := by
  induction w with
  | nil => simp [evalRAAG]
  | cons m u ih =>
    simp only [evalRAAG]
    rw [← mul_assoc, evalLetter_comm (hw m List.mem_cons_self), mul_assoc,
      ih (fun x hx => hw x (List.mem_cons_of_mem m hx)), ← mul_assoc]

lemma evalLetter_comm_of_mem_Lk {l : RLetter} {g : Matrix.GeneralLinearGroup Idx ℤ}
    (hg : g ∈ LkGrp l.1) : evalLetter l * g = g * evalLetter l := by
  obtain ⟨w, hw, rfl⟩ := mem_subG_iff_exists_word.mp hg
  exact evalLetter_comm_list fun m hm => (hw m hm).1

/-- Left-descent set `I_L(g)` of an element `g ∈ G5`, defined directly via `evalRAAG`'s matrix action! -/
def LeftDescent (g : Matrix.GeneralLinearGroup Idx ℤ) (l : RLetter) : Prop :=
  g.val.mulVec x0 (l.1, !l.2) < 0

lemma leftDescent_iff_reduced {w : List RLetter} (hw : RAAGReduced w) (l : RLetter) :
    LeftDescent (evalRAAG w) l ↔ RAAGCanMoveLeft l w :=
  (raag_reduced_canMoveLeft_iff hw l).symm

lemma canMoveLeft_append_singleton (s x : RLetter) (w : List RLetter) :
    RAAGCanMoveLeft s (w ++ [x]) ↔
      RAAGCanMoveLeft s w ∨ (s = x ∧ ∀ m ∈ w, adj5 x.1 m.1 = true) := by
  induction w with
  | nil =>
    simp only [List.nil_append, RAAGCanMoveLeft, false_or, List.not_mem_nil, IsEmpty.forall_iff,
      implies_true, and_true, and_false, or_false]
    exact eq_comm
  | cons a u ih =>
    simp only [List.cons_append, RAAGCanMoveLeft, List.mem_cons, forall_eq_or_imp, ih]
    constructor
    · rintro (rfl | ⟨hsa, h1 | ⟨rfl, hu⟩⟩)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr ⟨hsa, h1⟩)
      · exact Or.inr ⟨rfl, hsa, hu⟩
    · rintro ((rfl | ⟨hsa, h1⟩) | ⟨rfl, hxa, hu⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨hsa, Or.inl h1⟩
      · exact Or.inr ⟨hxa, Or.inr ⟨rfl, hu⟩⟩

lemma leftDescent_mul_letter {g : Matrix.GeneralLinearGroup Idx ℤ} (hg : g ∈ Pgrp)
    (x : RLetter) (hx : x.1 ≠ 4) (s : RLetter)
    (hs : LeftDescent (g * evalLetter x) s) :
    LeftDescent g s ∨ (s = x ∧ g ∈ LkGrp x.1) := by
  obtain ⟨w0, hw0, rfl⟩ := mem_subG_iff_exists_word.mp hg
  let w := reduceRAAG w0
  have hw : RAAGReduced w := reduceRAAG_reduced w0
  have hw_eval : evalRAAG w = evalRAAG w0 := reduceRAAG_eval w0
  have hw_P : ∀ m ∈ w, inP m.1 := fun m hm => hw0 m ((reduceRAAG_sublist w0).subset hm)
  rw [← hw_eval] at hs ⊢
  let w' := reduceRAAG (w ++ [x])
  have hw' : RAAGReduced w' := reduceRAAG_reduced (w ++ [x])
  have hw'_eval : evalRAAG w' = evalRAAG w * evalLetter x := by
    rw [reduceRAAG_eval, evalRAAG_append]; simp [evalRAAG]
  by_cases hlen : w'.length = w.length + 1
  · have hred_wx : RAAGReduced (w ++ [x]) := by
      have hsub := reduceRAAG_sublist (w ++ [x])
      have heq : w' = w ++ [x] := hsub.eq_of_length (by simpa [w'] using hlen)
      exact heq ▸ hw'
    have hs' : LeftDescent (evalRAAG (w ++ [x])) s := by
      simpa [evalRAAG_append, evalRAAG] using hs
    rw [leftDescent_iff_reduced hred_wx, canMoveLeft_append_singleton] at hs'
    rcases hs' with h1 | ⟨rfl, hall⟩
    · exact Or.inl ((leftDescent_iff_reduced hw s).mpr h1)
    · refine Or.inr ⟨rfl, (mem_subG_iff_reduced hw).mpr fun m hm => ⟨hall m hm, hw_P m hm⟩⟩
  · have hlt : w'.length < w.length + 1 :=
      lt_of_le_of_ne (by simpa using reduceRAAG_length_le (w ++ [x])) hlen
    have hback_eval : evalRAAG (w' ++ [invL x]) = evalRAAG w := by
      rw [evalRAAG_append, hw'_eval]; simp [evalRAAG, evalLetter_inv, mul_assoc]
    have hperm_back := raag_perm_of_eval_eq hw (reduceRAAG_reduced (w' ++ [invL x]))
      ((reduceRAAG_eval (w' ++ [invL x])).trans hback_eval).symm
    have hle_len : w.length ≤ w'.length + 1 := by
      calc w.length = (reduceRAAG (w' ++ [invL x])).length := hperm_back.length_eq
        _ ≤ (w' ++ [invL x]).length := reduceRAAG_length_le _
        _ = w'.length + 1 := by simp
    have hmod : w'.length % 2 = (w.length + 1) % 2 := by
      simpa [w'] using reduceRAAG_length_mod2 (w ++ [x])
    have hred_back : RAAGReduced (w' ++ [invL x]) := by
      have hsub := reduceRAAG_sublist (w' ++ [invL x])
      have heq_len : (reduceRAAG (w' ++ [invL x])).length = (w' ++ [invL x]).length := by
        rw [← hperm_back.length_eq, List.length_append, List.length_singleton]
        omega
      have heq : reduceRAAG (w' ++ [invL x]) = w' ++ [invL x] := hsub.eq_of_length heq_len
      exact heq ▸ reduceRAAG_reduced (w' ++ [invL x])
    rw [← hw'_eval, leftDescent_iff_reduced hw'] at hs
    left
    rw [← hback_eval, leftDescent_iff_reduced hred_back, canMoveLeft_append_singleton]
    exact Or.inl hs

lemma mem_of_canMoveLeft {l : RLetter} {w : List RLetter} (h : RAAGCanMoveLeft l w) : l ∈ w := by
  induction w with
  | nil => cases h
  | cons a tl ih =>
    rcases h with rfl | ⟨_, ht⟩
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem a (ih ht)

lemma leftDescent_inv_of_mul_mem_Lk {g : Matrix.GeneralLinearGroup Idx ℤ}
    {x : RLetter} (h : g * evalLetter x ∈ LkGrp x.1) :
    LeftDescent g (invL x) := by
  obtain ⟨u0, hu0, heq⟩ := mem_subG_iff_exists_word.mp h
  let u := reduceRAAG u0
  have hu : RAAGReduced u := reduceRAAG_reduced u0
  have hu_Lk : ∀ m ∈ u, inLk x.1 m.1 := fun m hm => hu0 m ((reduceRAAG_sublist u0).subset hm)
  have hu_eval : evalRAAG u = g * evalLetter x := (reduceRAAG_eval u0).trans heq
  have hg_eq : g = evalRAAG (invL x :: u) := by
    have hcomm : evalLetter (invL x) * evalRAAG u = evalRAAG u * evalLetter (invL x) :=
      evalLetter_comm_of_mem_Lk (by rw [invL]; exact evalRAAG_mem_subG hu_Lk)
    rw [evalRAAG, hcomm, hu_eval, evalLetter_inv, mul_assoc, mul_inv_cancel, mul_one]
  have hred : RAAGReduced (invL x :: u) := by
    refine ⟨?_, hu⟩
    intro hcm
    rw [invL_invL] at hcm
    have hadj := (hu_Lk x (mem_of_canMoveLeft hcm)).1
    rw [adj5_irrefl] at hadj; cases hadj
  rw [hg_eq, leftDescent_iff_reduced hred]
  exact Or.inl rfl

/-- If `w` is not `RAAGReduced`, extract a cancelling pair `(l, invL l)` with all letters between
them commuting with `l`. -/
lemma exists_cancel_pair {w : List RLetter} (hnr : ¬ RAAGReduced w) :
    ∃ (u v t : List RLetter) (l : RLetter),
      w = u ++ [l] ++ v ++ [invL l] ++ t ∧ ∀ m ∈ v, adj5 l.1 m.1 = true := by
  induction w with
  | nil => exact (hnr trivial).elim
  | cons a rest ih =>
    simp only [RAAGReduced, not_and_or, not_not] at hnr
    rcases hnr with hcm | hnr_rest
    · have hsplit : ∀ {r : List RLetter} {k : RLetter}, RAAGCanMoveLeft k r →
          ∃ v t, r = v ++ [k] ++ t ∧ ∀ m ∈ v, adj5 k.1 m.1 = true := by
        intro r k h
        induction r with
        | nil => cases h
        | cons x xs ihx =>
          rcases h with rfl | ⟨hadj, hxs⟩
          · exact ⟨[], xs, by simp, by simp⟩
          · obtain ⟨v, t, rfl, hv⟩ := ihx hxs
            exact ⟨x :: v, t, by simp, fun m hm => by
              rcases List.mem_cons.mp hm with rfl | hm'
              · exact hadj
              · exact hv m hm'⟩
      obtain ⟨v, t, rfl, hv⟩ := hsplit hcm
      exact ⟨[], v, t, a, by simp, fun m hm => by simpa [invL] using hv m hm⟩
    · obtain ⟨u, v, t, l, rfl, hv⟩ := ih hnr_rest
      exact ⟨a :: u, v, t, l, by simp [List.append_assoc], hv⟩

lemma inL_of_adj5_four {v : Gen5} (h : adj5 4 v = true) : inL v := by
  fin_cases v <;> simp [adj5, inL] at h ⊢

lemma evalLetter_mem_L_of_adj5_four {l : RLetter} (h : adj5 l.1 4 = true) :
    evalLetter l ∈ Lgrp := by
  have hl : inL l.1 := inL_of_adj5_four (by rw [adj5_symm]; exact h)
  have hg : genGL l.1 ∈ Lgrp := Subgroup.subset_closure ⟨l.1, hl, rfl⟩
  rcases l with ⟨v, _ | _⟩
  · simp only [evalLetter, Bool.false_eq_true, ↓reduceIte]; exact inv_mem hg
  · simp only [evalLetter, ↓reduceIte]; exact hg

/-- Extract the list of `P`-words between consecutive `e`-letters as `(p0, [(b1, p1), ...])`. -/
def eBlocks : List RLetter → List RLetter × List (Bool × List RLetter)
  | [] => ([], [])
  | l :: w =>
    let (p0, segs) := eBlocks w
    if l.1 = 4 then ([], (l.2, p0) :: segs)
    else (l :: p0, segs)

/-- No pinch on `segs : List (Bool × List RLetter)`. -/
def SegsNoPinch : List (Bool × List RLetter) → Prop
  | [] => True
  | [_] => True
  | (b₁, w₁) :: (b₂, w₂) :: rest =>
    (b₁ = !b₂ → evalRAAG w₁ ∉ Lgrp) ∧ SegsNoPinch ((b₂, w₂) :: rest)

/-- RIGHT-multiplication invariance: `∃ ℓ ∈ Lgrp, evalRAAG p₂ = evalRAAG p₁ * ℓ`!
Since `a * (p₁ * ℓ) = (a * p₁) * ℓ`, this passes trivially through `a :: _`! -/
lemma eBlocks_adj_swap_rightL (x y : RLetter) (hxy : adj5 x.1 y.1 = true) (u v : List RLetter) :
    let (p₁, s₁) := eBlocks (u ++ [x, y] ++ v)
    let (p₂, s₂) := eBlocks (u ++ [y, x] ++ v)
    (∃ ℓ ∈ Lgrp, evalRAAG p₂ = evalRAAG p₁ * ℓ) ∧
    (s₁.map Prod.fst = s₂.map Prod.fst) ∧
    (SegsNoPinch s₁ → SegsNoPinch s₂) := by
  induction u with
  | nil =>
    simp only [List.nil_append, List.cons_append]
    rcases hvb : eBlocks v with ⟨p0, segs⟩
    by_cases hx4 : x.1 = 4
    · have hy4 : y.1 ≠ 4 := by intro h; rw [hx4, h, adj5_irrefl] at hxy; cases hxy
      have hyL : evalLetter y ∈ Lgrp := evalLetter_mem_L_of_adj5_four (by rw [adj5_symm, ← hx4]; exact hxy)
      simp only [eBlocks, hvb, if_pos hx4, if_neg hy4]
      refine ⟨⟨evalLetter y, hyL, by simp [evalRAAG]⟩, rfl, ?_⟩
      cases segs with
      | nil => intro _; trivial
      | cons s rest =>
        rcases s with ⟨b2, w2⟩
        simp only [SegsNoPinch]
        intro hnp
        refine ⟨fun hb hp0 => hnp.1 hb (by simpa [evalRAAG] using mul_mem hyL hp0), hnp.2⟩
    · by_cases hy4 : y.1 = 4
      · have hxL : evalLetter x ∈ Lgrp := evalLetter_mem_L_of_adj5_four (by rw [← hy4]; exact hxy)
        simp only [eBlocks, hvb, if_pos hy4, if_neg hx4]
        refine ⟨⟨(evalLetter x)⁻¹, inv_mem hxL, by simp [evalRAAG]⟩, rfl, ?_⟩
        cases segs with
        | nil => intro _; trivial
        | cons s rest =>
          rcases s with ⟨b2, w2⟩
          simp only [SegsNoPinch]
          intro hnp
          refine ⟨fun hb hxp0 => hnp.1 hb ?_, hnp.2⟩
          have : evalRAAG p0 = (evalLetter x)⁻¹ * evalRAAG (x :: p0) := by simp [evalRAAG]
          rw [this]; exact mul_mem (inv_mem hxL) hxp0
      · simp only [eBlocks, hvb, if_neg hx4, if_neg hy4]
        have heq : evalRAAG (x :: y :: p0) = evalRAAG (y :: x :: p0) := by
          simp only [evalRAAG, ← mul_assoc, evalLetter_comm hxy]
        exact ⟨⟨1, one_mem _, by rw [heq, mul_one]⟩, by simp, id⟩
  | cons a rest ih =>
    simp only [List.cons_append]
    rcases h1 : eBlocks (rest ++ [x, y] ++ v) with ⟨p₁, s₁⟩
    rcases h2 : eBlocks (rest ++ [y, x] ++ v) with ⟨p₂, s₂⟩
    simp only [h1, h2] at ih
    obtain ⟨⟨ℓ, hℓ, hpEq⟩, hmap, hnp⟩ := ih
    simp only [eBlocks, h1, h2]
    by_cases ha4 : a.1 = 4
    · simp only [if_pos ha4]
      refine ⟨⟨1, one_mem _, by simp⟩, by simp [hmap], ?_⟩
      intro hnp1
      cases s₁ with
      | nil =>
        cases s₂ with
        | nil => trivial
        | cons _ _ => simp at hmap
      | cons t₁ r₁ =>
        cases s₂ with
        | nil => simp at hmap
        | cons t₂ r₂ =>
          rcases t₁ with ⟨b₁, w₁⟩
          rcases t₂ with ⟨b₂, w₂⟩
          simp only [List.map_cons, List.cons.injEq] at hmap
          obtain ⟨rfl, _⟩ := hmap
          simp only [SegsNoPinch] at hnp1 ⊢
          refine ⟨fun hb hp2 => hnp1.1 hb ?_, hnp hnp1.2⟩
          have : evalRAAG p₁ = evalRAAG p₂ * ℓ⁻¹ := by rw [hpEq, mul_assoc, mul_inv_cancel, mul_one]
          rw [this]; exact mul_mem hp2 (inv_mem hℓ)
    · simp only [if_neg ha4]
      exact ⟨⟨ℓ, hℓ, by simp [evalRAAG, hpEq, mul_assoc]⟩, hmap, hnp⟩

lemma eBlocks_adj_cancel (l : RLetter) (hl4 : l.1 ≠ 4) (u v : List RLetter) :
    let (p₁, s₁) := eBlocks (u ++ [l, invL l] ++ v)
    let (p₂, s₂) := eBlocks (u ++ v)
    evalRAAG p₂ = evalRAAG p₁ ∧
    s₁.map Prod.fst = s₂.map Prod.fst ∧
    (SegsNoPinch s₁ → SegsNoPinch s₂) := by
  induction u with
  | nil =>
    simp only [List.nil_append, List.cons_append]
    rcases hvb : eBlocks v with ⟨p0, segs⟩
    have hil4 : (invL l).1 ≠ 4 := hl4
    simp only [eBlocks, hvb, if_neg hl4, if_neg hil4]
    exact ⟨by simp [evalRAAG, evalLetter_inv, ← mul_assoc], by simp, id⟩
  | cons a rest ih =>
    simp only [List.cons_append]
    rcases h1 : eBlocks (rest ++ [l, invL l] ++ v) with ⟨p₁, s₁⟩
    rcases h2 : eBlocks (rest ++ v) with ⟨p₂, s₂⟩
    simp only [h1, h2] at ih
    obtain ⟨hpEq, hmap, hnp⟩ := ih
    simp only [eBlocks, h1, h2]
    by_cases ha4 : a.1 = 4
    · simp only [if_pos ha4]
      refine ⟨by simp, by simp [hmap], ?_⟩
      intro hnp1
      cases s₁ with
      | nil =>
        cases s₂ with
        | nil => trivial
        | cons _ _ => simp at hmap
      | cons t₁ r₁ =>
        cases s₂ with
        | nil => simp at hmap
        | cons t₂ r₂ =>
          rcases t₁ with ⟨b₁, w₁⟩; rcases t₂ with ⟨b₂, w₂⟩
          simp only [List.map_cons, List.cons.injEq] at hmap
          obtain ⟨rfl, _⟩ := hmap
          simp only [SegsNoPinch] at hnp1 ⊢
          exact ⟨fun hb hp2 => hnp1.1 hb (hpEq ▸ hp2), hnp hnp1.2⟩
    · simp only [if_neg ha4]
      exact ⟨by simp [evalRAAG, hpEq], hmap, hnp⟩

lemma eBlocks_move_left_to_right (l : RLetter) (u v t : List RLetter)
    (hv : ∀ m ∈ v, adj5 l.1 m.1 = true) :
    let (_, s₁) := eBlocks (u ++ [l] ++ v ++ t)
    let (_, s₂) := eBlocks (u ++ v ++ [l] ++ t)
    s₁.map Prod.fst = s₂.map Prod.fst ∧
    (SegsNoPinch s₁ → SegsNoPinch s₂) := by
  induction v generalizing u with
  | nil => simp
  | cons m ms ih =>
    have hstep := eBlocks_adj_swap_rightL l m (hv m List.mem_cons_self) u (ms ++ t)
    have hih := ih (u ++ [m]) (fun x hx => hv x (List.mem_cons_of_mem m hx))
    have heq1 : u ++ [l] ++ (m :: ms) ++ t = u ++ [l, m] ++ (ms ++ t) := by simp [List.append_assoc]
    have heq2 : u ++ [m, l] ++ (ms ++ t) = (u ++ [m]) ++ [l] ++ ms ++ t := by simp [List.append_assoc]
    have heq3 : (u ++ [m]) ++ ms ++ [l] ++ t = u ++ (m :: ms) ++ [l] ++ t := by simp [List.append_assoc]
    rw [heq1, ← heq3]
    rw [← heq2] at hih
    exact ⟨hstep.2.1.trans hih.1, fun h => hih.2 (hstep.2.2 h)⟩

lemma eBlocks_append_noE {v : List RLetter} (hv4 : ∀ m ∈ v, m.1 ≠ 4) (w : List RLetter) :
    eBlocks (v ++ w) = (v ++ (eBlocks w).1, (eBlocks w).2) := by
  induction v with
  | nil => simp
  | cons m ms ih =>
    simp only [List.cons_append, eBlocks, ih (fun x hx => hv4 x (List.mem_cons_of_mem m hx)),
      if_neg (hv4 m List.mem_cons_self)]

lemma segsNoPinch_of_cons {a : RLetter} {w : List RLetter}
    (h : SegsNoPinch (eBlocks (a :: w)).2) : SegsNoPinch (eBlocks w).2 := by
  simp only [eBlocks] at h
  split_ifs at h with ha4
  · cases hs : (eBlocks w).2 with
    | nil => trivial
    | cons s rest =>
      rw [hs] at h; exact h.2
  · exact h

lemma britton_eBlocks :
    ∀ (n : ℕ) (w : List RLetter),
      w.length = n →
      (eBlocks w).2 ≠ [] →
      SegsNoPinch (eBlocks w).2 →
      evalRAAG w ≠ 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro w hlen hne hnp
    by_cases hred : RAAGReduced w
    · intro h1
      have hnil := raag_reduced_eq_one hred h1
      subst hnil; exact hne rfl
    · obtain ⟨u, v, t, l, rfl, hv⟩ := exists_cancel_pair hred
      by_cases hl4 : l.1 = 4
      · exfalso
        have hv' : ∀ m ∈ v, adj5 4 m.1 = true := fun m hm => by rw [← hl4]; exact hv m hm
        have hv4 : ∀ m ∈ v, m.1 ≠ 4 := fun m hm => by
          intro h; have := hv' m hm; rw [h, adj5_irrefl] at this; cases this
        have hvL : evalRAAG v ∈ Lgrp := evalRAAG_mem_subG (fun m hm => inL_of_adj5_four (hv' m hm))
        -- Strip `u` from the front of `SegsNoPinch`
        have hstrip : ∀ (a b : List RLetter), SegsNoPinch (eBlocks (a ++ b)).2 → SegsNoPinch (eBlocks b).2 := by
          intro a b
          induction a with
          | nil => exact id
          | cons x xs ihx => exact fun h => ihx (segsNoPinch_of_cons h)
        have hnp' := hstrip u ([l] ++ v ++ [invL l] ++ t) (by simpa [List.append_assoc] using hnp)
        rcases l with ⟨v4, b⟩
        simp only at hl4; subst hl4
        have h1 : [((4 : Gen5), b)] ++ v ++ [invL ((4 : Gen5), b)] ++ t =
            (4, b) :: (v ++ (4, !b) :: t) := by simp [invL]
        rw [h1] at hnp'
        simp only [eBlocks, eBlocks_append_noE hv4, ↓reduceIte, List.append_nil, SegsNoPinch] at hnp'
        exact hnp'.1 (by simp) hvL
      · -- Move `l` past `v` to become adjacent to `invL l`, then cancel!
        have hmv := eBlocks_move_left_to_right l u v (invL l :: t) hv
        have hcan := eBlocks_adj_cancel l hl4 (u ++ v) t
        have heq1 : u ++ [l] ++ v ++ [invL l] ++ t = u ++ [l] ++ v ++ (invL l :: t) := by
          simp [List.append_assoc]
        have heq2 : u ++ v ++ [l] ++ (invL l :: t) = (u ++ v) ++ [l, invL l] ++ t := by
          simp [List.append_assoc]
        rw [heq1] at hnp hne hlen ⊢
        have hnp2 : SegsNoPinch (eBlocks ((u ++ v) ++ [l, invL l] ++ t)).2 := by
          rw [← heq2]; exact hmv.2 hnp
        have hnp3 : SegsNoPinch (eBlocks (u ++ v ++ t)).2 := by
          simpa [List.append_assoc] using hcan.2.2 hnp2
        have hmap : (eBlocks (u ++ [l] ++ v ++ (invL l :: t))).2.map Prod.fst =
            (eBlocks (u ++ v ++ t)).2.map Prod.fst := by
          have h1 := hmv.1
          rw [heq2] at h1
          simpa [List.append_assoc] using h1.trans hcan.2.1
        have hne3 : (eBlocks (u ++ v ++ t)).2 ≠ [] := by
          intro hnil; apply hne
          have := hmap; rw [hnil] at this; simpa using this
        have hcomm : evalLetter l * evalRAAG v = evalRAAG v * evalLetter l :=
          evalLetter_comm_list hv
        have heval : evalRAAG (u ++ [l] ++ v ++ (invL l :: t)) = evalRAAG (u ++ v ++ t) := by
          simp only [evalRAAG_append, evalRAAG, mul_one, evalLetter_inv, mul_assoc]
          rw [← mul_assoc (evalLetter l) (evalRAAG v), hcomm, mul_assoc, ← mul_assoc (evalLetter l),
            mul_inv_cancel, one_mul]
        rw [heval]
        exact ih (u ++ v ++ t).length (by simp at hlen ⊢; omega) (u ++ v ++ t) rfl hne3 hnp3

/-! ## Part 2: Purely Algebraic Kazachkov Realization (`V(Y)`, `F_{2r+1}`-cocycle, `V̂`, Transfer) -/

/-- A progression rule `(α, p, β, q)` pairing `α + p*k` with `β + q*k` (`k ∈ ℤ`). -/
structure ProgRule where
  α : ℤ
  p : ℕ
  β : ℤ
  q : ℕ
  hp : 0 < p
  hq : 0 < q

/-- Auxiliary rule `(0, 1, 0, 1)` at index `0`, and `rules[j]` at index `j.succ`. -/
def allRule (rules : List ProgRule) : Fin (rules.length + 1) → ProgRule
  | ⟨0, _⟩ => ⟨0, 1, 0, 1, by omega, by omega⟩
  | ⟨k + 1, hk⟩ => rules[k]'(by omega)

/-- Undirected edge in the progression graph `A(R)`. -/
def RuleStep (rules : List ProgRule) (n m : ℤ) : Prop :=
  ∃ j : Fin rules.length, ∃ k : ℤ,
    let ρ := rules[j]
    (n = ρ.α + (ρ.p : ℤ) * k ∧ m = ρ.β + (ρ.q : ℤ) * k) ∨
    (m = ρ.α + (ρ.p : ℤ) * k ∧ n = ρ.β + (ρ.q : ℤ) * k)

/-- Connectivity relation `~_R` in `A(R)`. -/
def RuleEquiv (rules : List ProgRule) : ℤ → ℤ → Prop :=
  Relation.ReflTransGen (RuleStep rules)

lemma ruleStep_symm {rules : List ProgRule} {n m : ℤ} (h : RuleStep rules n m) :
    RuleStep rules m n := by
  rcases h with ⟨j, k, h1 | h2⟩
  · exact ⟨j, k, Or.inr h1⟩
  · exact ⟨j, k, Or.inl h2⟩

lemma ruleEquiv_symm {rules : List ProgRule} {n m : ℤ} (h : RuleEquiv rules n m) :
    RuleEquiv rules m n := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.head (ruleStep_symm hstep) ih

/-- Pairwise disjointness of source progressions `α_j + p_j ℤ`. -/
def DisjointSources (rules : List ProgRule) : Prop :=
  ∀ i j : Fin rules.length, ∀ k₁ k₂ : ℤ,
    rules[i].α + (rules[i].p : ℤ) * k₁ = rules[j].α + (rules[j].p : ℤ) * k₂ → i = j

/-- Sink condition: `t` lies in no source progression. -/
def NotInSources (rules : List ProgRule) (t : ℤ) : Prop :=
  ∀ j : Fin rules.length, ∀ k : ℤ, t ≠ rules[j].α + (rules[j].p : ℤ) * k

/-- Canonical coordinates on cylinder `ℤ² / ℤ(p, -q)`: unique representative `(x', r)` with `0 ≤ r < q`. -/
def cylNorm (ρ : ProgRule) (x y : ℤ) : ℤ × Fin ρ.q :=
  (x + (ρ.p : ℤ) * (y / (ρ.q : ℤ)),
   ⟨(y % (ρ.q : ℤ)).toNat, by
      have hq0 : (0 : ℤ) < (ρ.q : ℤ) := Int.natCast_pos.mpr ρ.hq
      have h1 : 0 ≤ y % (ρ.q : ℤ) := Int.emod_nonneg y (ne_of_gt hq0)
      have h2 : y % (ρ.q : ℤ) < (ρ.q : ℤ) := Int.emod_lt_of_pos y hq0
      omega⟩)

lemma cylNorm_zero (ρ : ProgRule) (x : ℤ) : cylNorm ρ x 0 = (x, ⟨0, ρ.hq⟩) := by
  simp [cylNorm]

lemma cylNorm_eq_iff (ρ : ProgRule) (x₁ y₁ x₂ y₂ : ℤ) :
    cylNorm ρ x₁ y₁ = cylNorm ρ x₂ y₂ ↔
      ∃ k : ℤ, x₁ - x₂ = (ρ.p : ℤ) * k ∧ y₁ - y₂ = -((ρ.q : ℤ) * k) := by
  have hq0 : (0 : ℤ) < (ρ.q : ℤ) := Int.natCast_pos.mpr ρ.hq
  have hqne : (ρ.q : ℤ) ≠ 0 := ne_of_gt hq0
  have hd1 := Int.mul_ediv_add_emod y₁ (ρ.q : ℤ)
  have hd2 := Int.mul_ediv_add_emod y₂ (ρ.q : ℤ)
  have hm1 : 0 ≤ y₁ % (ρ.q : ℤ) := Int.emod_nonneg y₁ hqne
  have hm2 : 0 ≤ y₂ % (ρ.q : ℤ) := Int.emod_nonneg y₂ hqne
  constructor
  · intro heq
    simp only [cylNorm, Prod.mk.injEq, Fin.mk.injEq] at heq
    obtain ⟨hx, hr⟩ := heq
    have hrem : y₁ % (ρ.q : ℤ) = y₂ % (ρ.q : ℤ) := by omega
    refine ⟨y₂ / (ρ.q : ℤ) - y₁ / (ρ.q : ℤ), ?_, ?_⟩
    · linarith
    · nlinarith
  · rintro ⟨k, hx, hy⟩
    have hy1 : y₁ = y₂ + (ρ.q : ℤ) * (-k) := by linarith
    have hdiv : y₁ / (ρ.q : ℤ) = y₂ / (ρ.q : ℤ) + (-k) := by
      rw [hy1, Int.add_mul_ediv_left y₂ (-k) hqne]
    have hmod : y₁ % (ρ.q : ℤ) = y₂ % (ρ.q : ℤ) := by
      rw [hy1, Int.add_mul_emod_self_left]
    simp only [cylNorm, Prod.mk.injEq, Fin.mk.injEq]
    constructor
    · rw [hdiv]; linarith
    · rw [hmod]

/-- Quotient-free canonical vertex set `V(Y)` of Kazachkov's square complex `Y`. -/
inductive VY (rules : List ProgRule) where
  | planeA (n y : ℤ) (hy : ¬ (0 ≤ y ∧ y ≤ rules.length)) : VY rules
  | planeD (x m : ℤ) (hx : ¬ (0 ≤ x ∧ x ≤ rules.length)) : VY rules
  | cyl (i : Fin (rules.length + 1)) (c : ℤ × Fin (allRule rules i).q) : VY rules

/-- Embed `Π_A = ℤ²` into `VY rules`. -/
def inA (rules : List ProgRule) (n y : ℤ) : VY rules :=
  if h : 0 ≤ y ∧ y ≤ rules.length then
    VY.cyl ⟨y.toNat, by omega⟩ (n, ⟨0, (allRule rules ⟨y.toNat, by omega⟩).hq⟩)
  else
    VY.planeA n y h

/-- Embed `Π_D = ℤ²` into `VY rules`. -/
def inD (rules : List ProgRule) (x m : ℤ) : VY rules :=
  if h : 0 ≤ x ∧ x ≤ rules.length then
    let i : Fin (rules.length + 1) := ⟨x.toNat, by omega⟩
    let ρ := allRule rules i
    VY.cyl i (cylNorm ρ ρ.α (m - ρ.β))
  else
    VY.planeD x m h

/-- Embed cylinder `C_i` into `VY rules`. -/
def inCyl (rules : List ProgRule) (i : Fin (rules.length + 1)) (x y : ℤ) : VY rules :=
  VY.cyl i (cylNorm (allRule rules i) x y)

/-- Basepoint `o = v_0 = inA 0 0 = inD 0 0`. -/
def vPt (rules : List ProgRule) (n : ℤ) : VY rules := inA rules n 0

lemma vPt_eq_inD (rules : List ProgRule) (n : ℤ) : vPt rules n = inD rules 0 n := by
  simp only [vPt, inA, inD]
  have h0 : (0 : ℤ) ≤ 0 ∧ (0 : ℤ) ≤ rules.length := ⟨le_refl _, Int.natCast_nonneg _⟩
  rw [dif_pos h0, dif_pos h0]
  congr 1
  change (n, ⟨0, (allRule rules ⟨0, Nat.zero_lt_succ _⟩).hq⟩) = cylNorm (allRule rules ⟨0, Nat.zero_lt_succ _⟩) 0 (n - 0)
  simp [allRule, cylNorm]

lemma inA_eq_inCyl (rules : List ProgRule) (i : Fin (rules.length + 1)) (n : ℤ) :
    inA rules n (i.val : ℤ) = inCyl rules i n 0 := by
  have hi : (0 : ℤ) ≤ (i.val : ℤ) ∧ (i.val : ℤ) ≤ rules.length := ⟨Int.natCast_nonneg _, by omega⟩
  simp only [inA, dif_pos hi, inCyl, cylNorm_zero]
  have hfin : (⟨(i.val : ℤ).toNat, by omega⟩ : Fin (rules.length + 1)) = i := by
    ext; simp
  cases hfin; rfl

lemma inD_eq_inCyl (rules : List ProgRule) (i : Fin (rules.length + 1)) (m : ℤ) :
    inD rules (i.val : ℤ) m = inCyl rules i (allRule rules i).α (m - (allRule rules i).β) := by
  have hi : (0 : ℤ) ≤ (i.val : ℤ) ∧ (i.val : ℤ) ≤ rules.length := ⟨Int.natCast_nonneg _, by omega⟩
  simp only [inD, dif_pos hi, inCyl]
  have hfin : (⟨(i.val : ℤ).toNat, by omega⟩ : Fin (rules.length + 1)) = i := by
    ext; simp
  cases hfin; rfl

lemma inA_inj {rules : List ProgRule} {n₁ y₁ n₂ y₂ : ℤ}
    (h : inA rules n₁ y₁ = inA rules n₂ y₂) : n₁ = n₂ ∧ y₁ = y₂ := by
  by_cases h1 : 0 ≤ y₁ ∧ y₁ ≤ rules.length <;> by_cases h2 : 0 ≤ y₂ ∧ y₂ ≤ rules.length
  · simp only [inA, dif_pos h1, dif_pos h2] at h
    injection h with hi hc
    have hy : y₁ = y₂ := by
      have := congrArg Fin.val hi; simp at this; omega
    subst hy
    have hc' := eq_of_heq hc
    have hn : n₁ = n₂ := congrArg Prod.fst hc'
    exact ⟨hn, rfl⟩
  · simp only [inA, dif_pos h1, dif_neg h2] at h; cases h
  · simp only [inA, dif_neg h1, dif_pos h2] at h; cases h
  · simp only [inA, dif_neg h1, dif_neg h2] at h; cases h; exact ⟨rfl, rfl⟩

lemma inD_inj {rules : List ProgRule} {x₁ m₁ x₂ m₂ : ℤ}
    (h : inD rules x₁ m₁ = inD rules x₂ m₂) : x₁ = x₂ ∧ m₁ = m₂ := by
  by_cases h1 : 0 ≤ x₁ ∧ x₁ ≤ rules.length <;> by_cases h2 : 0 ≤ x₂ ∧ x₂ ≤ rules.length
  · simp only [inD, dif_pos h1, dif_pos h2] at h
    injection h with hi hc
    have hx : x₁ = x₂ := by
      have := congrArg Fin.val hi; simp at this; omega
    subst hx
    have hc' := eq_of_heq hc
    rw [cylNorm_eq_iff] at hc'
    obtain ⟨k, hk1, hk2⟩ := hc'
    have hp : (allRule rules ⟨x₁.toNat, by omega⟩).p ≠ 0 :=
      ne_of_gt (allRule rules ⟨x₁.toNat, by omega⟩).hp
    have hk0 : k = 0 := by
      have : ((allRule rules ⟨x₁.toNat, by omega⟩).p : ℤ) * k = 0 := by linarith
      rcases mul_eq_zero.mp this with hp0 | hk0
      · exact (hp (Int.ofNat_eq_zero.mp hp0)).elim
      · exact hk0
    subst hk0
    exact ⟨rfl, by linarith⟩
  · simp only [inD, dif_pos h1, dif_neg h2] at h; cases h
  · simp only [inD, dif_neg h1, dif_pos h2] at h; cases h
  · simp only [inD, dif_neg h1, dif_neg h2] at h; cases h; exact ⟨rfl, rfl⟩

lemma inA_eq_inD_iff (rules : List ProgRule) (n y x m : ℤ) :
    inA rules n y = inD rules x m ↔
      ∃ i : Fin (rules.length + 1), y = i.val ∧ x = i.val ∧
        ∃ k : ℤ, let ρ := allRule rules i; n = ρ.α + (ρ.p : ℤ) * k ∧ m = ρ.β + (ρ.q : ℤ) * k := by
  constructor
  · intro h
    by_cases hy : 0 ≤ y ∧ y ≤ rules.length <;> by_cases hx : 0 ≤ x ∧ x ≤ rules.length
    · simp only [inA, inD, dif_pos hy, dif_pos hx] at h
      injection h with hi hc
      let i : Fin (rules.length + 1) := ⟨y.toNat, by omega⟩
      have hyi : y = (i.val : ℤ) := by simp [i]; omega
      have hxi : x = (i.val : ℤ) := by
        have := congrArg Fin.val hi; simp [i] at this ⊢; omega
      have hxy : y = x := hyi.trans hxi.symm
      subst hxy
      have hc' : cylNorm (allRule rules i) n 0 =
          cylNorm (allRule rules i) (allRule rules i).α (m - (allRule rules i).β) := by
        rw [cylNorm_zero]
        exact eq_of_heq hc
      rw [cylNorm_eq_iff] at hc'
      obtain ⟨k, hk1, hk2⟩ := hc'
      exact ⟨i, hyi, hyi, k, by linarith, by linarith⟩
    · simp only [inA, inD, dif_pos hy, dif_neg hx] at h; cases h
    · simp only [inA, inD, dif_neg hy, dif_pos hx] at h; cases h
    · simp only [inA, inD, dif_neg hy, dif_neg hx] at h; cases h
  · rintro ⟨i, rfl, rfl, k, hn, hm⟩
    rw [inA_eq_inCyl, inD_eq_inCyl, inCyl, inCyl]
    congr 1
    rw [cylNorm_eq_iff]
    exact ⟨k, by linarith, by linarith⟩

/-! ### Explicit `F_{2r+1}`-cocycle and partial `P`-action on `VY rules` -/

abbrev FGen (r : ℕ) := Fin (r + 1) ⊕ Fin r
abbrev FGrp (r : ℕ) := FreeGroup (FGen r)

def Zgen {r : ℕ} (i : Fin (r + 1)) : FGrp r := FreeGroup.of (Sum.inl i)
def Wgen {r : ℕ} (j : Fin r) : FGrp r := FreeGroup.of (Sum.inr j)

/-- Cylinder gauge function `ψ_i(y) = Z_i^{-(y / q_i)}`. -/
def psiCyl (rules : List ProgRule) (i : Fin (rules.length + 1)) (y : ℤ) : FGrp rules.length :=
  (Zgen i) ^ (-(y / ((allRule rules i).q : ℤ)))

/-- Plane `Π_D` gauge function `Φ_D(x, m)`. -/
def phiD (rules : List ProgRule) (x m : ℤ) : FGrp rules.length :=
  if h : 0 ≤ x ∧ x ≤ rules.length then
    match hx : (⟨x.toNat, by omega⟩ : Fin (rules.length + 1)) with
    | ⟨0, _⟩ => psiCyl rules ⟨0, Nat.zero_lt_succ _⟩ m
    | ⟨k + 1, hk⟩ =>
      (Wgen ⟨k, by omega⟩)⁻¹ * psiCyl rules ⟨k + 1, hk⟩ (m - (allRule rules ⟨k + 1, hk⟩).β)
  else
    1

lemma phiD_step_c (rules : List ProgRule) (x m : ℤ) :
    (phiD rules x m)⁻¹ * phiD rules x (m + 1) =
      if h : 0 ≤ x ∧ x ≤ rules.length then
        let i : Fin (rules.length + 1) := ⟨x.toNat, by omega⟩
        (psiCyl rules i (m - (allRule rules i).β))⁻¹ * psiCyl rules i (m + 1 - (allRule rules i).β)
      else 1 := by
  by_cases h : 0 ≤ x ∧ x ≤ rules.length
  · simp only [phiD, dif_pos h]
    rcases hi : (⟨x.toNat, by omega⟩ : Fin (rules.length + 1)) with ⟨_ | k, hk⟩
    · simp [allRule]
    · simp only [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left]
  · simp [phiD, dif_neg h]

/-- Domain of each generator `v ∈ {0, 1, 2, 3}` on `VY rules`. -/
def domY (rules : List ProgRule) (v : Gen5) (y : VY rules) : Prop :=
  if v = 0 then
    match y with
    | VY.planeA _ _ _ => True
    | VY.planeD _ _ _ => False
    | VY.cyl _ (_, r) => r.val = 0
  else if v = 1 then
    match y with
    | VY.planeD _ _ _ => False
    | _ => True
  else if v = 2 then
    match y with
    | VY.planeA _ _ _ => False
    | _ => True
  else if v = 3 then
    match y with
    | VY.planeA _ _ _ => False
    | VY.planeD _ _ _ => True
    | VY.cyl i (x', _) => ((allRule rules i).p : ℤ) ∣ (x' - (allRule rules i).α)
  else False

lemma domY_zero_iff (rules : List ProgRule) (y : VY rules) :
    domY rules 0 y ↔ ∃ n k : ℤ, y = inA rules n k := by
  constructor
  · cases y with
    | planeA n k hk =>
      intro _; refine ⟨n, k, ?_⟩; simp [inA, dif_neg hk]
    | planeD _ _ _ => intro h; simp [domY] at h
    | cyl i c =>
      rcases c with ⟨x', r⟩
      intro h
      simp only [domY, ↓reduceIte] at h
      refine ⟨x', (i.val : ℤ), ?_⟩
      rw [inA_eq_inCyl, inCyl, cylNorm_zero]
      congr 1; ext <;> simp [h]
  · rintro ⟨n, k, rfl⟩
    simp only [inA]
    split_ifs <;> simp [domY]

lemma domY_three_iff (rules : List ProgRule) (y : VY rules) :
    domY rules 3 y ↔ ∃ x m : ℤ, y = inD rules x m := by
  constructor
  · cases y with
    | planeA _ _ _ => intro h; simp [domY] at h
    | planeD x m hx =>
      intro _; refine ⟨x, m, ?_⟩; simp [inD, dif_neg hx]
    | cyl i c =>
      rcases c with ⟨x', r⟩
      intro h
      simp only [domY, show (3 : Gen5) ≠ 0 by decide, show (3 : Gen5) ≠ 1 by decide,
        show (3 : Gen5) ≠ 2 by decide, ↓reduceIte] at h
      rcases h with ⟨k, hk⟩
      let ρ := allRule rules i
      refine ⟨(i.val : ℤ), ρ.β + (ρ.q : ℤ) * k + (r.val : ℤ), ?_⟩
      rw [inD_eq_inCyl, inCyl]
      congr 1
      have hsub : ρ.β + (ρ.q : ℤ) * k + (r.val : ℤ) - ρ.β = (ρ.q : ℤ) * k + (r.val : ℤ) := by ring
      have hqne : (ρ.q : ℤ) ≠ 0 := ne_of_gt (Int.natCast_pos.mpr ρ.hq)
      have hdiv : ((ρ.q : ℤ) * k + (r.val : ℤ)) / (ρ.q : ℤ) = k := by
        rw [add_comm, Int.add_mul_ediv_left _ _ hqne, Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr r.isLt), zero_add]
      have hmod : ((ρ.q : ℤ) * k + (r.val : ℤ)) % (ρ.q : ℤ) = (r.val : ℤ) := by
        rw [add_comm, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr r.isLt)]
      change (x', r) = cylNorm ρ ρ.α (ρ.β + (ρ.q : ℤ) * k + (r.val : ℤ) - ρ.β)
      simp only [cylNorm, hsub, hdiv, hmod, Prod.mk.injEq, Fin.ext_iff]
      exact ⟨by linarith, by simp⟩
  · rintro ⟨x, m, rfl⟩
    simp only [inD]
    split_ifs with hx
    · simp only [domY, show (3 : Gen5) ≠ 0 by decide, show (3 : Gen5) ≠ 1 by decide,
        show (3 : Gen5) ≠ 2 by decide, ↓reduceIte, cylNorm]
      exact ⟨(m - (allRule rules ⟨x.toNat, by omega⟩).β) / ((allRule rules ⟨x.toNat, by omega⟩).q : ℤ), by ring⟩
    · simp [domY]

/-- Explicit `VY` step and `F_{2r+1}` cocycle for a letter `l = (v, s)` (`v ≠ 4`). -/
def stepY (rules : List ProgRule) (l : RLetter) (y : VY rules) : VY rules :=
  let s : ℤ := if l.2 then 1 else -1
  if l.1 = 0 then
    match y with
    | VY.planeA n k _ => inA rules n (k + s)
    | VY.cyl i (x', _) => inA rules x' ((i.val : ℤ) + s)
    | _ => y
  else if l.1 = 1 then
    match y with
    | VY.planeA n k h => VY.planeA (n + s) k h
    | VY.cyl i (x', r) => VY.cyl i (x' + s, r)
    | _ => y
  else if l.1 = 2 then
    match y with
    | VY.planeD x m h => VY.planeD x (m + s) h
    | VY.cyl i (x', r) =>
      let ρ := allRule rules i
      if l.2 then
        if hr : r.val + 1 < ρ.q then VY.cyl i (x', ⟨r.val + 1, hr⟩)
        else VY.cyl i (x' + (ρ.p : ℤ), ⟨0, ρ.hq⟩)
      else
        if hr : 0 < r.val then VY.cyl i (x', ⟨r.val - 1, by omega⟩)
        else VY.cyl i (x' - (ρ.p : ℤ), ⟨ρ.q - 1, Nat.sub_lt ρ.hq Nat.zero_lt_one⟩)
    | _ => y
  else if l.1 = 3 then
    match y with
    | VY.planeD x m _ => inD rules (x + s) m
    | VY.cyl i (x', r) =>
      let ρ := allRule rules i
      let m := ρ.β + (ρ.q : ℤ) * ((x' - ρ.α) / (ρ.p : ℤ)) + (r.val : ℤ)
      inD rules ((i.val : ℤ) + s) m
    | _ => y
  else y

def cocycle (rules : List ProgRule) (l : RLetter) (y : VY rules) : FGrp rules.length :=
  let s : ℤ := if l.2 then 1 else -1
  if l.1 = 0 then 1
  else if l.1 = 1 then 1
  else if l.1 = 2 then
    match y with
    | VY.cyl i (_, r) =>
      let ρ := allRule rules i
      if l.2 then
        if r.val + 1 < ρ.q then 1 else (Zgen i)⁻¹
      else
        if 0 < r.val then 1 else Zgen i
    | _ => 1
  else if l.1 = 3 then
    match y with
    | VY.planeD x m _ => (phiD rules x m)⁻¹ * phiD rules (x + s) m
    | VY.cyl i (x', r) =>
      let ρ := allRule rules i
      let m := ρ.β + (ρ.q : ℤ) * ((x' - ρ.α) / (ρ.p : ℤ)) + (r.val : ℤ)
      (phiD rules (i.val : ℤ) m)⁻¹ * phiD rules ((i.val : ℤ) + s) m
    | _ => 1
  else 1

/-! ### Formulas for `stepY` and `cocycle` on `inA`, `inD`, `inCyl` -/

lemma stepY_a_inA (rules : List ProgRule) (b : Bool) (n k : ℤ) :
    stepY rules (0, b) (inA rules n k) = inA rules n (k + if b then 1 else -1) := by
  by_cases h : 0 ≤ k ∧ k ≤ rules.length
  · have hk : ((⟨k.toNat, by omega⟩ : Fin (rules.length + 1)).val : ℤ) = k := by simp; omega
    conv_lhs => rw [inA, dif_pos h]
    dsimp only [stepY]
    rw [if_pos rfl, hk]
  · conv_lhs => rw [inA, dif_neg h]
    dsimp only [stepY]
    rw [if_pos rfl]

lemma cocycle_a (rules : List ProgRule) (b : Bool) (y : VY rules) :
    cocycle rules (0, b) y = 1 := by
  simp [cocycle]

lemma stepY_b_inA (rules : List ProgRule) (b : Bool) (n k : ℤ) :
    stepY rules (1, b) (inA rules n k) = inA rules (n + if b then 1 else -1) k := by
  simp only [inA, stepY, show (1 : Gen5) ≠ 0 by decide, ↓reduceIte]
  split_ifs <;> rfl

lemma stepY_b_inCyl (rules : List ProgRule) (b : Bool) (i : Fin (rules.length + 1)) (x y : ℤ) :
    stepY rules (1, b) (inCyl rules i x y) = inCyl rules i (x + if b then 1 else -1) y := by
  simp only [inCyl, stepY, show (1 : Gen5) ≠ 0 by decide, ↓reduceIte, cylNorm]
  congr 1; ext
  · ring
  · rfl

lemma cocycle_b (rules : List ProgRule) (b : Bool) (y : VY rules) :
    cocycle rules (1, b) y = 1 := by
  simp [cocycle]

lemma stepY_c_inCyl (rules : List ProgRule) (b : Bool) (i : Fin (rules.length + 1)) (x y : ℤ) :
    stepY rules (2, b) (inCyl rules i x y) = inCyl rules i x (y + if b then 1 else -1) := by
  have hq0 : (0 : ℤ) < ((allRule rules i).q : ℤ) := Int.natCast_pos.mpr (allRule rules i).hq
  have hqne : ((allRule rules i).q : ℤ) ≠ 0 := ne_of_gt hq0
  have hd := Int.mul_ediv_add_emod y ((allRule rules i).q : ℤ)
  have hm0 : 0 ≤ y % ((allRule rules i).q : ℤ) := Int.emod_nonneg y hqne
  have hm1 : y % ((allRule rules i).q : ℤ) < ((allRule rules i).q : ℤ) := Int.emod_lt_of_pos y hq0
  simp only [inCyl, stepY, show (2 : Gen5) ≠ 0 by decide, show (2 : Gen5) ≠ 1 by decide, ↓reduceIte]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hr : 0 < (cylNorm (allRule rules i) x y).2.val
    · rw [dif_pos hr]
      dsimp only [cylNorm] at hr ⊢
      have hdiv : (y + -1) / ((allRule rules i).q : ℤ) = y / ((allRule rules i).q : ℤ) := by
        have hdecomp : y + -1 = ((allRule rules i).q : ℤ) * (y / ((allRule rules i).q : ℤ)) +
            (y % ((allRule rules i).q : ℤ) - 1) := by linarith
        rw [hdecomp, add_comm, Int.add_mul_ediv_left _ _ hqne,
          Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]
      have hmod : (y + -1) % ((allRule rules i).q : ℤ) = y % ((allRule rules i).q : ℤ) - 1 := by
        have hdecomp : y + -1 = ((allRule rules i).q : ℤ) * (y / ((allRule rules i).q : ℤ)) +
            (y % ((allRule rules i).q : ℤ) - 1) := by linarith
        rw [hdecomp, add_comm, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
      apply congrArg (VY.cyl i); apply Prod.ext
      · exact congrArg (fun z => x + ((allRule rules i).p : ℤ) * z) hdiv.symm
      · apply Fin.ext; dsimp only; rw [hmod]; omega
    · rw [dif_neg hr]
      dsimp only [cylNorm] at hr ⊢
      have hrem0 : y % ((allRule rules i).q : ℤ) = 0 := by omega
      have hdiv : (y + -1) / ((allRule rules i).q : ℤ) = y / ((allRule rules i).q : ℤ) - 1 := by
        have hdecomp : y + -1 = ((allRule rules i).q : ℤ) * (y / ((allRule rules i).q : ℤ) - 1) +
            (((allRule rules i).q : ℤ) - 1) := by linarith
        rw [hdecomp, add_comm, Int.add_mul_ediv_left _ _ hqne,
          Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]
      have hmod : (y + -1) % ((allRule rules i).q : ℤ) = ((allRule rules i).q : ℤ) - 1 := by
        have hdecomp : y + -1 = ((allRule rules i).q : ℤ) * (y / ((allRule rules i).q : ℤ) - 1) +
            (((allRule rules i).q : ℤ) - 1) := by linarith
        rw [hdecomp, add_comm, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
      apply congrArg (VY.cyl i); apply Prod.ext
      · change x + ((allRule rules i).p : ℤ) * (y / ((allRule rules i).q : ℤ)) - ((allRule rules i).p : ℤ) =
          x + ((allRule rules i).p : ℤ) * ((y + -1) / ((allRule rules i).q : ℤ))
        rw [hdiv]; ring
      · apply Fin.ext; dsimp only; rw [hmod]; omega
  · simp only [↓reduceIte]
    by_cases hr : (cylNorm (allRule rules i) x y).2.val + 1 < (allRule rules i).q
    · rw [dif_pos hr]
      dsimp only [cylNorm] at hr ⊢
      have hdiv : (y + 1) / ((allRule rules i).q : ℤ) = y / ((allRule rules i).q : ℤ) := by
        have hdecomp : y + 1 = ((allRule rules i).q : ℤ) * (y / ((allRule rules i).q : ℤ)) +
            (y % ((allRule rules i).q : ℤ) + 1) := by linarith
        rw [hdecomp, add_comm, Int.add_mul_ediv_left _ _ hqne,
          Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]
      have hmod : (y + 1) % ((allRule rules i).q : ℤ) = y % ((allRule rules i).q : ℤ) + 1 := by
        have hdecomp : y + 1 = ((allRule rules i).q : ℤ) * (y / ((allRule rules i).q : ℤ)) +
            (y % ((allRule rules i).q : ℤ) + 1) := by linarith
        rw [hdecomp, add_comm, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
      apply congrArg (VY.cyl i); apply Prod.ext
      · exact congrArg (fun z => x + ((allRule rules i).p : ℤ) * z) hdiv.symm
      · apply Fin.ext; dsimp only; rw [hmod]; omega
    · rw [dif_neg hr]
      dsimp only [cylNorm] at hr ⊢
      have hremq : y % ((allRule rules i).q : ℤ) = ((allRule rules i).q : ℤ) - 1 := by omega
      have hdiv : (y + 1) / ((allRule rules i).q : ℤ) = y / ((allRule rules i).q : ℤ) + 1 := by
        have hdecomp : y + 1 = ((allRule rules i).q : ℤ) * (y / ((allRule rules i).q : ℤ) + 1) := by linarith
        rw [hdecomp, Int.mul_ediv_cancel_left _ hqne]
      have hmod : (y + 1) % ((allRule rules i).q : ℤ) = 0 := by
        have hdecomp : y + 1 = ((allRule rules i).q : ℤ) * (y / ((allRule rules i).q : ℤ) + 1) := by linarith
        rw [hdecomp, Int.mul_emod_right]
      apply congrArg (VY.cyl i); apply Prod.ext
      · change x + ((allRule rules i).p : ℤ) * (y / ((allRule rules i).q : ℤ)) + ((allRule rules i).p : ℤ) =
          x + ((allRule rules i).p : ℤ) * ((y + 1) / ((allRule rules i).q : ℤ))
        rw [hdiv]; ring
      · apply Fin.ext; dsimp only; rw [hmod]; simp

lemma cocycle_c_inCyl (rules : List ProgRule) (b : Bool) (i : Fin (rules.length + 1)) (x y : ℤ) :
    cocycle rules (2, b) (inCyl rules i x y) =
      (psiCyl rules i y)⁻¹ * psiCyl rules i (y + if b then 1 else -1) := by
  let ρ := allRule rules i
  have hq0 : (0 : ℤ) < (ρ.q : ℤ) := Int.natCast_pos.mpr ρ.hq
  have hqne : (ρ.q : ℤ) ≠ 0 := ne_of_gt hq0
  have hd := Int.mul_ediv_add_emod y (ρ.q : ℤ)
  have hm0 : 0 ≤ y % (ρ.q : ℤ) := Int.emod_nonneg y hqne
  have hm1 : y % (ρ.q : ℤ) < (ρ.q : ℤ) := Int.emod_lt_of_pos y hq0
  simp only [inCyl, cocycle, show (2 : Gen5) ≠ 0 by decide, show (2 : Gen5) ≠ 1 by decide,
    ↓reduceIte, cylNorm, psiCyl]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hr : 0 < (y % (ρ.q : ℤ)).toNat
    · rw [if_pos hr]
      have hdiv : (y + -1) / (ρ.q : ℤ) = y / (ρ.q : ℤ) := by
        have hdecomp : y + -1 = (ρ.q : ℤ) * (y / (ρ.q : ℤ)) + (y % (ρ.q : ℤ) - 1) := by linarith
        rw [hdecomp, add_comm, Int.add_mul_ediv_left _ _ hqne,
          Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]
      rw [hdiv, inv_mul_cancel]
    · rw [if_neg hr]
      have hrem0 : y % (ρ.q : ℤ) = 0 := by omega
      have hdiv : (y + -1) / (ρ.q : ℤ) = y / (ρ.q : ℤ) - 1 := by
        have hdecomp : y + -1 = (ρ.q : ℤ) * (y / (ρ.q : ℤ) - 1) + ((ρ.q : ℤ) - 1) := by linarith
        rw [hdecomp, add_comm, Int.add_mul_ediv_left _ _ hqne,
          Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]
      rw [hdiv, ← zpow_neg, ← zpow_add]
      have : -( -(y / (ρ.q : ℤ))) + -(y / (ρ.q : ℤ) - 1) = 1 := by ring
      rw [this, zpow_one]
  · simp only [↓reduceIte]
    by_cases hr : (y % (ρ.q : ℤ)).toNat + 1 < ρ.q
    · rw [if_pos hr]
      have hdiv : (y + 1) / (ρ.q : ℤ) = y / (ρ.q : ℤ) := by
        have hdecomp : y + 1 = (ρ.q : ℤ) * (y / (ρ.q : ℤ)) + (y % (ρ.q : ℤ) + 1) := by linarith
        rw [hdecomp, add_comm, Int.add_mul_ediv_left _ _ hqne,
          Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]
      rw [hdiv, inv_mul_cancel]
    · rw [if_neg hr]
      have hremq : y % (ρ.q : ℤ) = (ρ.q : ℤ) - 1 := by omega
      have hdiv : (y + 1) / (ρ.q : ℤ) = y / (ρ.q : ℤ) + 1 := by
        have hdecomp : y + 1 = (ρ.q : ℤ) * (y / (ρ.q : ℤ) + 1) := by linarith
        rw [hdecomp, Int.mul_ediv_cancel_left _ hqne]
      rw [hdiv, ← zpow_neg, ← zpow_add]
      have : -( -(y / (ρ.q : ℤ))) + -(y / (ρ.q : ℤ) + 1) = -1 := by ring
      rw [this, zpow_neg_one]

lemma stepY_c_inD (rules : List ProgRule) (b : Bool) (x m : ℤ) :
    stepY rules (2, b) (inD rules x m) = inD rules x (m + if b then 1 else -1) := by
  by_cases hx : 0 ≤ x ∧ x ≤ rules.length
  · let i : Fin (rules.length + 1) := ⟨x.toNat, by omega⟩
    have hxi : x = (i.val : ℤ) := by simp [i]; omega
    rw [hxi, inD_eq_inCyl, inD_eq_inCyl, stepY_c_inCyl]
    congr 1; ring
  · simp [inD, dif_neg hx, stepY]

lemma cocycle_c_inD (rules : List ProgRule) (b : Bool) (x m : ℤ) :
    cocycle rules (2, b) (inD rules x m) = (phiD rules x m)⁻¹ * phiD rules x (m + if b then 1 else -1) := by
  by_cases hx : 0 ≤ x ∧ x ≤ rules.length
  · let i : Fin (rules.length + 1) := ⟨x.toNat, by omega⟩
    have hxi : x = (i.val : ℤ) := by simp [i]; omega
    rw [hxi, inD_eq_inCyl, cocycle_c_inCyl]
    have hi_le : (0 : ℤ) ≤ (i.val : ℤ) ∧ (i.val : ℤ) ≤ rules.length := ⟨Int.natCast_nonneg _, by omega⟩
    simp only [phiD, dif_pos hi_le]
    rcases i with ⟨_ | k, hk⟩
    · simp only [Int.ofNat_zero, Int.toNat_zero, allRule, sub_zero]
    · simp only [Int.toNat_natCast, mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left]
      congr 2; ring
  · simp [inD, dif_neg hx, cocycle, phiD]

lemma stepY_d_inD (rules : List ProgRule) (b : Bool) (x m : ℤ) :
    stepY rules (3, b) (inD rules x m) = inD rules (x + if b then 1 else -1) m := by
  by_cases hx : 0 ≤ x ∧ x ≤ rules.length
  · let i : Fin (rules.length + 1) := ⟨x.toNat, by omega⟩
    have hxi : x = (i.val : ℤ) := by simp [i]; omega
    rw [hxi, inD_eq_inCyl, inCyl]
    simp only [stepY, show (3 : Gen5) ≠ 0 by decide, show (3 : Gen5) ≠ 1 by decide,
      show (3 : Gen5) ≠ 2 by decide, ↓reduceIte, cylNorm]
    let ρ := allRule rules i
    have hpne : (ρ.p : ℤ) ≠ 0 := ne_of_gt (Int.natCast_pos.mpr ρ.hp)
    have hqne : (ρ.q : ℤ) ≠ 0 := ne_of_gt (Int.natCast_pos.mpr ρ.hq)
    have hm_eq : ρ.β + (ρ.q : ℤ) * ((ρ.α + (ρ.p : ℤ) * ((m - ρ.β) / (ρ.q : ℤ)) - ρ.α) / (ρ.p : ℤ)) +
        (((m - ρ.β) % (ρ.q : ℤ)).toNat : ℤ) = m := by
      have h1 : ρ.α + (ρ.p : ℤ) * ((m - ρ.β) / (ρ.q : ℤ)) - ρ.α =
          (ρ.p : ℤ) * ((m - ρ.β) / (ρ.q : ℤ)) := by ring
      rw [h1, Int.mul_ediv_cancel_left _ hpne]
      have h0 : 0 ≤ (m - ρ.β) % (ρ.q : ℤ) := Int.emod_nonneg _ hqne
      have hd := Int.mul_ediv_add_emod (m - ρ.β) (ρ.q : ℤ)
      omega
    rw [hm_eq]
  · simp [inD, dif_neg hx, stepY]

lemma cocycle_d_inD (rules : List ProgRule) (b : Bool) (x m : ℤ) :
    cocycle rules (3, b) (inD rules x m) =
      (phiD rules x m)⁻¹ * phiD rules (x + if b then 1 else -1) m := by
  by_cases hx : 0 ≤ x ∧ x ≤ rules.length
  · let i : Fin (rules.length + 1) := ⟨x.toNat, by omega⟩
    have hxi : x = (i.val : ℤ) := by simp [i]; omega
    rw [hxi, inD_eq_inCyl, inCyl]
    simp only [cocycle, show (3 : Gen5) ≠ 0 by decide, show (3 : Gen5) ≠ 1 by decide,
      show (3 : Gen5) ≠ 2 by decide, ↓reduceIte, cylNorm]
    let ρ := allRule rules i
    have hpne : (ρ.p : ℤ) ≠ 0 := ne_of_gt (Int.natCast_pos.mpr ρ.hp)
    have hqne : (ρ.q : ℤ) ≠ 0 := ne_of_gt (Int.natCast_pos.mpr ρ.hq)
    have hm_eq : ρ.β + (ρ.q : ℤ) * ((ρ.α + (ρ.p : ℤ) * ((m - ρ.β) / (ρ.q : ℤ)) - ρ.α) / (ρ.p : ℤ)) +
        (((m - ρ.β) % (ρ.q : ℤ)).toNat : ℤ) = m := by
      have h1 : ρ.α + (ρ.p : ℤ) * ((m - ρ.β) / (ρ.q : ℤ)) - ρ.α =
          (ρ.p : ℤ) * ((m - ρ.β) / (ρ.q : ℤ)) := by ring
      rw [h1, Int.mul_ediv_cancel_left _ hpne]
      have h0 : 0 ≤ (m - ρ.β) % (ρ.q : ℤ) := Int.emod_nonneg _ hqne
      have hd := Int.mul_ediv_add_emod (m - ρ.β) (ρ.q : ℤ)
      omega
    rw [hm_eq]
  · simp [inD, dif_neg hx, cocycle]

/-! ### Partial-action axioms: domain invariance, inverses, and commuting squares -/

lemma stepY_inv {rules : List ProgRule} {l : RLetter} {y : VY rules} (h : domY rules l.1 y) :
    domY rules l.1 (stepY rules l y) ∧
    stepY rules (invL l) (stepY rules l y) = y ∧
    cocycle rules l y * cocycle rules (invL l) (stepY rules l y) = 1 := by
  rcases l with ⟨v, b⟩
  fin_cases v <;> dsimp only at h ⊢
  · -- a = 0
    change domY rules 0 y at h
    change domY rules 0 (stepY rules (0, b) y) ∧
      stepY rules (invL (0, b)) (stepY rules (0, b) y) = y ∧
      cocycle rules (0, b) y * cocycle rules (invL (0, b)) (stepY rules (0, b) y) = 1
    obtain ⟨n, k, rfl⟩ := (domY_zero_iff rules y).mp h
    rw [stepY_a_inA, cocycle_a, invL, stepY_a_inA, cocycle_a]
    refine ⟨(domY_zero_iff rules _).mpr ⟨_, _, rfl⟩, ?_, by simp⟩
    cases b <;> simp
  · -- b = 1
    cases y with
    | planeA n k hk =>
      simp only [stepY, cocycle, invL, domY]
      cases b <;> simp
    | planeD _ _ _ => simp [domY] at h
    | cyl i c =>
      rcases c with ⟨x', r⟩
      simp only [stepY, cocycle, invL, domY]
      cases b <;> simp
  · -- c = 2
    change domY rules 2 y at h
    change domY rules 2 (stepY rules (2, b) y) ∧
      stepY rules (invL (2, b)) (stepY rules (2, b) y) = y ∧
      cocycle rules (2, b) y * cocycle rules (invL (2, b)) (stepY rules (2, b) y) = 1
    cases y with
    | planeA _ _ _ => simp [domY] at h
    | planeD x m hx =>
      simp only [stepY, cocycle, invL, domY]
      cases b <;> simp
    | cyl i c =>
      rcases c with ⟨x', r⟩
      have hy : VY.cyl i (x', r) = inCyl rules i x' (r.val : ℤ) := by
        simp only [inCyl, cylNorm]
        have hdiv : (r.val : ℤ) / ((allRule rules i).q : ℤ) = 0 :=
          Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr r.isLt)
        have hmod : (r.val : ℤ) % ((allRule rules i).q : ℤ) = (r.val : ℤ) :=
          Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr r.isLt)
        congr 1; ext <;> simp [hdiv, hmod]
      rw [hy, stepY_c_inCyl, cocycle_c_inCyl, invL, stepY_c_inCyl, cocycle_c_inCyl]
      refine ⟨by simp [inCyl, domY], ?_, ?_⟩
      · cases b <;> simp
      · cases b <;> simp [mul_assoc]
  · -- d = 3
    change domY rules 3 y at h
    change domY rules 3 (stepY rules (3, b) y) ∧
      stepY rules (invL (3, b)) (stepY rules (3, b) y) = y ∧
      cocycle rules (3, b) y * cocycle rules (invL (3, b)) (stepY rules (3, b) y) = 1
    obtain ⟨x, m, rfl⟩ := (domY_three_iff rules y).mp h
    rw [stepY_d_inD, cocycle_d_inD, invL, stepY_d_inD, cocycle_d_inD]
    refine ⟨(domY_three_iff rules _).mpr ⟨_, _, rfl⟩, ?_, ?_⟩
    · cases b <;> simp
    · cases b <;> simp [mul_assoc]
  · simp [domY] at h

lemma domY_comm_inv {rules : List ProgRule} {l m : RLetter} (hlm : adj5 l.1 m.1 = true)
    (hl4 : l.1 ≠ 4) (hm4 : m.1 ≠ 4) {y : VY rules} (hl : domY rules l.1 y) :
    domY rules m.1 (stepY rules l y) ↔ domY rules m.1 y := by
  rcases l with ⟨u, b₁⟩; rcases m with ⟨v, b₂⟩
  fin_cases u <;> fin_cases v <;> dsimp only at hlm hl4 hm4 hl ⊢ <;> simp [adj5] at hlm hl4 hm4
  · -- (0, 1): a preserves domY b
    change domY rules 1 (stepY rules (0, b₁) y) ↔ domY rules 1 y
    obtain ⟨n, k, rfl⟩ := (domY_zero_iff rules y).mp hl
    rw [stepY_a_inA]
    have hdom1 : ∀ m j : ℤ, domY rules 1 (inA rules m j) := fun m j => by
      by_cases h : 0 ≤ j ∧ j ≤ rules.length <;> simp [inA, domY, h]
    exact iff_of_true (hdom1 _ _) (hdom1 _ _)
  · -- (1, 0): b preserves domY a
    cases y with
    | planeA n k hk => simp [stepY, domY]
    | planeD _ _ _ => simp [domY] at hl
    | cyl i c => rcases c with ⟨x', r⟩; simp [stepY, domY]
  · -- (1, 2): b preserves domY c
    cases y with
    | planeA n k hk => simp [stepY, domY]
    | planeD _ _ _ => simp [domY] at hl
    | cyl i c => rcases c with ⟨x', r⟩; simp [stepY, domY]
  · -- (2, 1): c preserves domY b
    change domY rules 1 (stepY rules (2, b₁) y) ↔ domY rules 1 y
    cases y with
    | planeA _ _ _ => simp [domY] at hl
    | planeD x m hx => simp [stepY, domY]
    | cyl i c =>
      rcases c with ⟨x', r⟩
      have hcyl : ∃ c', stepY rules (2, b₁) (VY.cyl i (x', r)) = VY.cyl i c' := by
        simp only [stepY, show (2 : Gen5) ≠ 0 by decide, show (2 : Gen5) ≠ 1 by decide, ↓reduceIte]
        cases b₁ <;> (split_ifs <;> exact ⟨_, rfl⟩)
      obtain ⟨c', hc'⟩ := hcyl
      rw [hc']; simp [domY]
  · -- (2, 3): c preserves domY d
    change domY rules 3 (stepY rules (2, b₁) y) ↔ domY rules 3 y
    have hl' : domY rules (2, b₁).1 y := hl
    constructor
    · intro h
      obtain ⟨x, m, heq⟩ := (domY_three_iff rules _).mp h
      have hback := (stepY_inv hl').2.1
      rw [heq, invL, stepY_c_inD] at hback
      exact (domY_three_iff rules y).mpr ⟨x, m + if !b₁ then 1 else -1, hback.symm⟩
    · intro h
      obtain ⟨x, m, rfl⟩ := (domY_three_iff rules y).mp h
      rw [stepY_c_inD]
      exact (domY_three_iff rules _).mpr ⟨_, _, rfl⟩
  · -- (3, 2): d preserves domY c
    change domY rules 2 (stepY rules (3, b₁) y) ↔ domY rules 2 y
    obtain ⟨x, m, rfl⟩ := (domY_three_iff rules y).mp hl
    rw [stepY_d_inD]
    have hdom2 : ∀ x' m' : ℤ, domY rules 2 (inD rules x' m') := fun x' m' => by
      by_cases h : 0 ≤ x' ∧ x' ≤ rules.length <;> simp [inD, domY, h]
    exact iff_of_true (hdom2 _ _) (hdom2 _ _)

lemma stepY_comm {rules : List ProgRule} {l m : RLetter} (hlm : adj5 l.1 m.1 = true)
    (hl4 : l.1 ≠ 4) (hm4 : m.1 ≠ 4) {y : VY rules}
    (hl : domY rules l.1 y) (hm : domY rules m.1 y) :
    stepY rules m (stepY rules l y) = stepY rules l (stepY rules m y) ∧
    cocycle rules l y * cocycle rules m (stepY rules l y) =
      cocycle rules m y * cocycle rules l (stepY rules m y) := by
  rcases l with ⟨u, b₁⟩; rcases m with ⟨v, b₂⟩
  fin_cases u <;> fin_cases v <;> dsimp only at hlm hl4 hm4 hl hm ⊢ <;> simp [adj5] at hlm hl4 hm4
  · -- (0, 1)
    obtain ⟨n, k, rfl⟩ := (domY_zero_iff rules y).mp hl
    simp [stepY_a_inA, stepY_b_inA, cocycle_a, cocycle_b]
  · -- (1, 0)
    obtain ⟨n, k, rfl⟩ := (domY_zero_iff rules y).mp hm
    simp [stepY_a_inA, stepY_b_inA, cocycle_a, cocycle_b]
  · -- (1, 2)
    cases y with
    | planeA _ _ _ => simp [domY] at hm
    | planeD _ _ _ => simp [domY] at hl
    | cyl i c =>
      rcases c with ⟨x', r⟩
      have hy : VY.cyl i (x', r) = inCyl rules i x' (r.val : ℤ) := by
        simp only [inCyl, cylNorm]
        have hdiv : (r.val : ℤ) / ((allRule rules i).q : ℤ) = 0 :=
          Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr r.isLt)
        have hmod : (r.val : ℤ) % ((allRule rules i).q : ℤ) = (r.val : ℤ) :=
          Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr r.isLt)
        congr 1; ext <;> simp [hdiv, hmod]
      rw [hy]
      simp [stepY_b_inCyl, stepY_c_inCyl, cocycle_b, cocycle_c_inCyl]
  · -- (2, 1)
    cases y with
    | planeA _ _ _ => simp [domY] at hl
    | planeD _ _ _ => simp [domY] at hm
    | cyl i c =>
      rcases c with ⟨x', r⟩
      have hy : VY.cyl i (x', r) = inCyl rules i x' (r.val : ℤ) := by
        simp only [inCyl, cylNorm]
        have hdiv : (r.val : ℤ) / ((allRule rules i).q : ℤ) = 0 :=
          Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr r.isLt)
        have hmod : (r.val : ℤ) % ((allRule rules i).q : ℤ) = (r.val : ℤ) :=
          Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr r.isLt)
        congr 1; ext <;> simp [hdiv, hmod]
      rw [hy]
      simp [stepY_b_inCyl, stepY_c_inCyl, cocycle_b, cocycle_c_inCyl]
  · -- (2, 3)
    obtain ⟨x, m, rfl⟩ := (domY_three_iff rules y).mp hm
    simp [stepY_c_inD, stepY_d_inD, cocycle_c_inD, cocycle_d_inD, mul_assoc]
  · -- (3, 2)
    obtain ⟨x, m, rfl⟩ := (domY_three_iff rules y).mp hl
    simp [stepY_c_inD, stepY_d_inD, cocycle_c_inD, cocycle_d_inD, mul_assoc]

/-! ### Total `P`-action on `VHat rules` -/

structure VHat (rules : List ProgRule) where
  f : FGrp rules.length
  y : VY rules
  g : Matrix.GeneralLinearGroup Idx ℤ
  hgP : g ∈ Pgrp
  hred : ∀ s : RLetter, LeftDescent g s → ¬ domY rules s.1 y

lemma vHat_ext {rules : List ProgRule} {a b : VHat rules}
    (hf : a.f = b.f) (hy : a.y = b.y) (hg : a.g = b.g) : a = b := by
  cases a; cases b; simp only at hf hy hg; subst hf hy hg; rfl

lemma leftDescent_one (s : RLetter) : ¬ LeftDescent 1 s := by
  simp [LeftDescent, x0]

/-- Base state `(f, v, 1) ∈ VHat rules`. -/
def mkVHat (rules : List ProgRule) (f : FGrp rules.length) (y : VY rules) : VHat rules :=
  ⟨f, y, 1, one_mem _, fun s h => (leftDescent_one s h).elim⟩

lemma leftDescent_mem_Lk {g : Matrix.GeneralLinearGroup Idx ℤ} {u : Gen5}
    (hg : g ∈ LkGrp u) {s : RLetter} (hs : LeftDescent g s) : adj5 u s.1 = true ∧ s.1 ≠ 4 := by
  obtain ⟨w0, hw0, rfl⟩ := mem_subG_iff_exists_word.mp hg
  let w := reduceRAAG w0
  have hw : RAAGReduced w := reduceRAAG_reduced w0
  rw [← reduceRAAG_eval w0, leftDescent_iff_reduced hw] at hs
  exact hw0 s ((reduceRAAG_sublist w0).subset (mem_of_canMoveLeft hs))

/-- Action of a single `P`-letter `l` (`l.1 ≠ 4`) on `VHat rules`. -/
noncomputable def actLetter (rules : List ProgRule) (l : RLetter) (hl : l.1 ≠ 4)
    (st : VHat rules) : VHat rules := by
  classical
  exact if h : domY rules l.1 st.y ∧ st.g ∈ LkGrp l.1 then
    ⟨st.f * cocycle rules l st.y, stepY rules l st.y, st.g, st.hgP, fun s hs => by
      have hlk := leftDescent_mem_Lk h.2 hs
      rw [domY_comm_inv hlk.1 hl hlk.2 h.1]
      exact st.hred s hs⟩
  else
    ⟨st.f, st.y, st.g * evalLetter l,
      mul_mem st.hgP (by
        have hgen : genGL l.1 ∈ Pgrp := genGL_mem_P hl
        rcases l with ⟨v, _ | _⟩
        · simp only [evalLetter, Bool.false_eq_true, ↓reduceIte]; exact inv_mem hgen
        · simp only [evalLetter, ↓reduceIte]; exact hgen),
      fun s hs => by
        rcases leftDescent_mul_letter st.hgP l hl s hs with hs1 | ⟨rfl, hglk⟩
        · exact st.hred s hs1
        · intro hdom; exact h ⟨hdom, hglk⟩⟩

lemma actLetter_pos (rules : List ProgRule) (l : RLetter) (hl : l.1 ≠ 4) (st : VHat rules)
    (h : domY rules l.1 st.y ∧ st.g ∈ LkGrp l.1) :
    (actLetter rules l hl st).f = st.f * cocycle rules l st.y ∧
    (actLetter rules l hl st).y = stepY rules l st.y ∧
    (actLetter rules l hl st).g = st.g := by
  classical
  simp [actLetter, dif_pos h]

lemma actLetter_neg (rules : List ProgRule) (l : RLetter) (hl : l.1 ≠ 4) (st : VHat rules)
    (h : ¬ (domY rules l.1 st.y ∧ st.g ∈ LkGrp l.1)) :
    (actLetter rules l hl st).f = st.f ∧
    (actLetter rules l hl st).y = st.y ∧
    (actLetter rules l hl st).g = st.g * evalLetter l := by
  classical
  simp [actLetter, dif_neg h]

lemma actLetter_inv (rules : List ProgRule) (l : RLetter) (hl : l.1 ≠ 4) (st : VHat rules) :
    actLetter rules (invL l) hl (actLetter rules l hl st) = st := by
  by_cases h : domY rules l.1 st.y ∧ st.g ∈ LkGrp l.1
  · obtain ⟨hf1, hy1, hg1⟩ := actLetter_pos rules l hl st h
    have hinv := stepY_inv h.1
    have h2 : domY rules (invL l).1 (actLetter rules l hl st).y ∧ (actLetter rules l hl st).g ∈ LkGrp (invL l).1 :=
      ⟨hy1 ▸ hinv.1, hg1 ▸ h.2⟩
    obtain ⟨hf2, hy2, hg2⟩ := actLetter_pos rules (invL l) hl (actLetter rules l hl st) h2
    apply vHat_ext
    · rw [hf2, hf1, hy1, mul_assoc, hinv.2.2, mul_one]
    · rw [hy2, hy1, hinv.2.1]
    · rw [hg2, hg1]
  · obtain ⟨hf1, hy1, hg1⟩ := actLetter_neg rules l hl st h
    have h2 : ¬ (domY rules (invL l).1 (actLetter rules l hl st).y ∧
        (actLetter rules l hl st).g ∈ LkGrp (invL l).1) := by
      rw [hy1, hg1]
      rintro ⟨hd, hmul⟩
      have hld := leftDescent_inv_of_mul_mem_Lk (by simpa [invL] using hmul)
      exact st.hred (invL l) hld hd
    obtain ⟨hf2, hy2, hg2⟩ := actLetter_neg rules (invL l) hl (actLetter rules l hl st) h2
    apply vHat_ext (hf2.trans hf1) (hy2.trans hy1)
    rw [hg2, hg1, evalLetter_inv, mul_assoc, mul_inv_cancel, mul_one]

lemma actLetter_comm (rules : List ProgRule) {l m : RLetter}
    (hlm : adj5 l.1 m.1 = true) (hl4 : l.1 ≠ 4) (hm4 : m.1 ≠ 4) (st : VHat rules) :
    actLetter rules m hm4 (actLetter rules l hl4 st) =
      actLetter rules l hl4 (actLetter rules m hm4 st) := by
  have hl_mem_Lkm : evalLetter l ∈ LkGrp m.1 := by
    have hg : genGL l.1 ∈ LkGrp m.1 := Subgroup.subset_closure ⟨l.1, ⟨by rw [adj5_symm]; exact hlm, hl4⟩, rfl⟩
    rcases l with ⟨v, _ | _⟩
    · simp only [evalLetter, Bool.false_eq_true, ↓reduceIte]; exact inv_mem hg
    · simp only [evalLetter, ↓reduceIte]; exact hg
  have hm_mem_Lkl : evalLetter m ∈ LkGrp l.1 := by
    have hg : genGL m.1 ∈ LkGrp l.1 := Subgroup.subset_closure ⟨m.1, ⟨hlm, hm4⟩, rfl⟩
    rcases m with ⟨v, _ | _⟩
    · simp only [evalLetter, Bool.false_eq_true, ↓reduceIte]; exact inv_mem hg
    · simp only [evalLetter, ↓reduceIte]; exact hg
  by_cases hl : domY rules l.1 st.y ∧ st.g ∈ LkGrp l.1 <;>
    by_cases hm : domY rules m.1 st.y ∧ st.g ∈ LkGrp m.1
  · obtain ⟨hf1, hy1, hg1⟩ := actLetter_pos rules l hl4 st hl
    obtain ⟨hf2, hy2, hg2⟩ := actLetter_pos rules m hm4 st hm
    have hm' : domY rules m.1 (actLetter rules l hl4 st).y ∧ (actLetter rules l hl4 st).g ∈ LkGrp m.1 :=
      ⟨hy1 ▸ (domY_comm_inv hlm hl4 hm4 hl.1).mpr hm.1, hg1 ▸ hm.2⟩
    have hl' : domY rules l.1 (actLetter rules m hm4 st).y ∧ (actLetter rules m hm4 st).g ∈ LkGrp l.1 :=
      ⟨hy2 ▸ (domY_comm_inv (by rw [adj5_symm]; exact hlm) hm4 hl4 hm.1).mpr hl.1, hg2 ▸ hl.2⟩
    obtain ⟨hf12, hy12, hg12⟩ := actLetter_pos rules m hm4 _ hm'
    obtain ⟨hf21, hy21, hg21⟩ := actLetter_pos rules l hl4 _ hl'
    have hsc := stepY_comm hlm hl4 hm4 hl.1 hm.1
    apply vHat_ext
    · rw [hf12, hf21, hf1, hf2, hy1, hy2, mul_assoc, mul_assoc, hsc.2]
    · rw [hy12, hy21, hy1, hy2, hsc.1]
    · rw [hg12, hg21, hg1, hg2]
  · obtain ⟨hf1, hy1, hg1⟩ := actLetter_pos rules l hl4 st hl
    obtain ⟨hf2, hy2, hg2⟩ := actLetter_neg rules m hm4 st hm
    have hm' : ¬ (domY rules m.1 (actLetter rules l hl4 st).y ∧ (actLetter rules l hl4 st).g ∈ LkGrp m.1) := by
      rw [hy1, hg1]; intro h; exact hm ⟨(domY_comm_inv hlm hl4 hm4 hl.1).mp h.1, h.2⟩
    have hl' : domY rules l.1 (actLetter rules m hm4 st).y ∧ (actLetter rules m hm4 st).g ∈ LkGrp l.1 :=
      ⟨hy2 ▸ hl.1, hg2 ▸ mul_mem hl.2 hm_mem_Lkl⟩
    obtain ⟨hf12, hy12, hg12⟩ := actLetter_neg rules m hm4 _ hm'
    obtain ⟨hf21, hy21, hg21⟩ := actLetter_pos rules l hl4 _ hl'
    apply vHat_ext
    · rw [hf12, hf21, hf1, hf2, hy2]
    · rw [hy12, hy21, hy1, hy2]
    · rw [hg12, hg21, hg1, hg2]
  · obtain ⟨hf1, hy1, hg1⟩ := actLetter_neg rules l hl4 st hl
    obtain ⟨hf2, hy2, hg2⟩ := actLetter_pos rules m hm4 st hm
    have hm' : domY rules m.1 (actLetter rules l hl4 st).y ∧ (actLetter rules l hl4 st).g ∈ LkGrp m.1 :=
      ⟨hy1 ▸ hm.1, hg1 ▸ mul_mem hm.2 hl_mem_Lkm⟩
    have hl' : ¬ (domY rules l.1 (actLetter rules m hm4 st).y ∧ (actLetter rules m hm4 st).g ∈ LkGrp l.1) := by
      rw [hy2, hg2]; intro h; exact hl ⟨(domY_comm_inv (by rw [adj5_symm]; exact hlm) hm4 hl4 hm.1).mp h.1, h.2⟩
    obtain ⟨hf12, hy12, hg12⟩ := actLetter_pos rules m hm4 _ hm'
    obtain ⟨hf21, hy21, hg21⟩ := actLetter_neg rules l hl4 _ hl'
    apply vHat_ext
    · rw [hf12, hf21, hf1, hf2, hy1]
    · rw [hy12, hy21, hy1, hy2]
    · rw [hg12, hg21, hg1, hg2]
  · obtain ⟨hf1, hy1, hg1⟩ := actLetter_neg rules l hl4 st hl
    obtain ⟨hf2, hy2, hg2⟩ := actLetter_neg rules m hm4 st hm
    have hm' : ¬ (domY rules m.1 (actLetter rules l hl4 st).y ∧ (actLetter rules l hl4 st).g ∈ LkGrp m.1) := by
      rw [hy1, hg1]; intro h; exact hm ⟨h.1, by simpa [mul_assoc] using mul_mem h.2 (inv_mem hl_mem_Lkm)⟩
    have hl' : ¬ (domY rules l.1 (actLetter rules m hm4 st).y ∧ (actLetter rules m hm4 st).g ∈ LkGrp l.1) := by
      rw [hy2, hg2]; intro h; exact hl ⟨h.1, by simpa [mul_assoc] using mul_mem h.2 (inv_mem hm_mem_Lkl)⟩
    obtain ⟨hf12, hy12, hg12⟩ := actLetter_neg rules m hm4 _ hm'
    obtain ⟨hf21, hy21, hg21⟩ := actLetter_neg rules l hl4 _ hl'
    apply vHat_ext (by rw [hf12, hf21, hf1, hf2]) (by rw [hy12, hy21, hy1, hy2])
    rw [hg12, hg21, hg1, hg2, mul_assoc, evalLetter_comm hlm, ← mul_assoc]

/-- Fold `actLetter` left-to-right along a `P`-word `w`. -/
noncomputable def actWord (rules : List ProgRule) :
    ∀ (w : List RLetter), (∀ l ∈ w, l.1 ≠ 4) → VHat rules → VHat rules
  | [], _, st => st
  | l :: u, hw, st =>
    actWord rules u (fun m hm => hw m (List.mem_cons_of_mem l hm))
      (actLetter rules l (hw l List.mem_cons_self) st)

lemma actWord_append (rules : List ProgRule) (w₁ w₂ : List RLetter)
    (hw₁ : ∀ l ∈ w₁, l.1 ≠ 4) (hw₂ : ∀ l ∈ w₂, l.1 ≠ 4) (st : VHat rules) :
    actWord rules (w₁ ++ w₂)
      (fun l hl => by rcases List.mem_append.mp hl with h | h <;> [exact hw₁ l h; exact hw₂ l h]) st =
    actWord rules w₂ hw₂ (actWord rules w₁ hw₁ st) := by
  induction w₁ generalizing st with
  | nil => rfl
  | cons l u ih =>
    simp only [List.cons_append, actWord]
    exact ih (fun m hm => hw₁ m (List.mem_cons_of_mem l hm)) _

lemma actWord_removeLeft (rules : List ProgRule) {m : RLetter} {w : List RLetter}
    (hm : RAAGCanMoveLeft m w) (hw : ∀ l ∈ w, l.1 ≠ 4) (st : VHat rules) :
    actWord rules w hw st =
      actWord rules (removeLeft m w)
        (fun l hl => hw l ((removeLeft_perm hm).symm.subset (List.mem_cons_of_mem m hl)))
        (actLetter rules m (hw m (mem_of_canMoveLeft hm)) st) := by
  induction w generalizing st with
  | nil => cases hm
  | cons x u ih =>
    by_cases hxm : x = m
    · subst hxm
      simp [removeLeft, actWord]
    · rcases hm with rfl | ⟨hadj, hu⟩
      · exact (hxm rfl).elim
      · simp only [removeLeft, if_neg hxm, actWord]
        rw [ih hu (fun l hl => hw l (List.mem_cons_of_mem x hl))]
        congr 1
        exact (actLetter_comm rules hadj (hw m (mem_of_canMoveLeft (Or.inr ⟨hadj, hu⟩)))
          (hw x List.mem_cons_self) st).symm

lemma actWord_reduceRAAG (rules : List ProgRule) (w : List RLetter)
    (hw : ∀ l ∈ w, l.1 ≠ 4) (st : VHat rules) :
    actWord rules (reduceRAAG w)
      (fun l hl => hw l ((reduceRAAG_sublist w).subset hl)) st =
    actWord rules w hw st := by
  induction w generalizing st with
  | nil => rfl
  | cons l u ih =>
    simp only [reduceRAAG, actWord]
    have hu : ∀ m ∈ u, m.1 ≠ 4 := fun m hm => hw m (List.mem_cons_of_mem l hm)
    have hru : ∀ m ∈ reduceRAAG u, m.1 ≠ 4 := fun m hm => hu m ((reduceRAAG_sublist u).subset hm)
    split_ifs with h
    · rw [← ih hu]
      rw [actWord_removeLeft rules h hru]
      have hinv := actLetter_inv rules l (hw l List.mem_cons_self) st
      rw [hinv]
    · simp only [actWord]
      exact ih hu _

/-- Well-definedness: any two `P`-words with the same `evalRAAG` act identically on `VHat rules`! -/
lemma actWord_eq_of_eval_eq (rules : List ProgRule) :
    ∀ {w₁ w₂ : List RLetter} (hw₁ : ∀ l ∈ w₁, l.1 ≠ 4) (hw₂ : ∀ l ∈ w₂, l.1 ≠ 4),
      evalRAAG w₁ = evalRAAG w₂ →
      ∀ st : VHat rules, actWord rules w₁ hw₁ st = actWord rules w₂ hw₂ st := by
  -- First prove for reduced words by induction on `w₁`
  have hred : ∀ {w₁ w₂ : List RLetter} (hr₁ : RAAGReduced w₁) (hr₂ : RAAGReduced w₂)
      (hw₁ : ∀ l ∈ w₁, l.1 ≠ 4) (hw₂ : ∀ l ∈ w₂, l.1 ≠ 4),
      evalRAAG w₁ = evalRAAG w₂ →
      ∀ st : VHat rules, actWord rules w₁ hw₁ st = actWord rules w₂ hw₂ st := by
    intro w₁
    induction w₁ with
    | nil =>
      intro w₂ _ hr₂ _ _ heq st
      have hnil := raag_reduced_eq_one hr₂ heq.symm
      subst hnil; rfl
    | cons l u ih =>
      intro w₂ hr₁ hr₂ hw₁ hw₂ heq st
      have hl₂ : RAAGCanMoveLeft l w₂ := by
        rw [raag_reduced_canMoveLeft_iff hr₂, ← heq, ← raag_reduced_canMoveLeft_iff hr₁]
        exact Or.inl rfl
      rw [actWord, actWord_removeLeft rules hl₂ hw₂]
      have heq' : evalRAAG u = evalRAAG (removeLeft l w₂) := by
        have h1 := removeLeft_eval hl₂
        rw [evalRAAG, h1] at heq
        exact mul_left_cancel heq
      exact ih hr₁.2 (removeLeft_reduced hl₂ hr₂)
        (fun m hm => hw₁ m (List.mem_cons_of_mem l hm)) _ heq' _
  intro w₁ w₂ hw₁ hw₂ heq st
  rw [← actWord_reduceRAAG rules w₁ hw₁ st, ← actWord_reduceRAAG rules w₂ hw₂ st]
  exact hred (reduceRAAG_reduced w₁) (reduceRAAG_reduced w₂) _ _
    (by rw [reduceRAAG_eval, reduceRAAG_eval, heq]) st

/-- Total right action of `Pgrp` on `VHat rules`. -/
noncomputable def actP (rules : List ProgRule) (g : Matrix.GeneralLinearGroup Idx ℤ)
    (hg : g ∈ Pgrp) (st : VHat rules) : VHat rules :=
  let hw := (mem_subG_iff_exists_word.mp hg)
  actWord rules hw.choose hw.choose_spec.1 st

lemma actP_evalRAAG (rules : List ProgRule) (w : List RLetter) (hw : ∀ l ∈ w, l.1 ≠ 4)
    (st : VHat rules) :
    actP rules (evalRAAG w) (evalRAAG_mem_subG hw) st = actWord rules w hw st := by
  unfold actP
  exact actWord_eq_of_eval_eq rules _ hw (mem_subG_iff_exists_word.mp (evalRAAG_mem_subG hw)).choose_spec.2 st

lemma actP_congr (rules : List ProgRule) {g₁ g₂ : Matrix.GeneralLinearGroup Idx ℤ}
    (h : g₁ = g₂) (hg₁ : g₁ ∈ Pgrp) (hg₂ : g₂ ∈ Pgrp) (st : VHat rules) :
    actP rules g₁ hg₁ st = actP rules g₂ hg₂ st := by
  subst h; rfl

lemma actP_mul (rules : List ProgRule) {g₁ g₂ : Matrix.GeneralLinearGroup Idx ℤ}
    (hg₁ : g₁ ∈ Pgrp) (hg₂ : g₂ ∈ Pgrp) (st : VHat rules) :
    actP rules (g₁ * g₂) (mul_mem hg₁ hg₂) st = actP rules g₂ hg₂ (actP rules g₁ hg₁ st) := by
  obtain ⟨w₁, hw₁, rfl⟩ := mem_subG_iff_exists_word.mp hg₁
  obtain ⟨w₂, hw₂, rfl⟩ := mem_subG_iff_exists_word.mp hg₂
  have h12 : ∀ l ∈ w₁ ++ w₂, l.1 ≠ 4 := fun l hl => by
    rcases List.mem_append.mp hl with h | h <;> [exact hw₁ l h; exact hw₂ l h]
  calc actP rules (evalRAAG w₁ * evalRAAG w₂) (mul_mem hg₁ hg₂) st
      = actP rules (evalRAAG (w₁ ++ w₂)) (evalRAAG_mem_subG h12) st :=
          actP_congr rules (evalRAAG_append w₁ w₂).symm _ _ st
    _ = actWord rules (w₁ ++ w₂) h12 st := actP_evalRAAG rules (w₁ ++ w₂) h12 st
    _ = actWord rules w₂ hw₂ (actWord rules w₁ hw₁ st) := actWord_append rules w₁ w₂ hw₁ hw₂ st
    _ = actP rules (evalRAAG w₂) hg₂ (actP rules (evalRAAG w₁) hg₁ st) := by
          rw [actP_evalRAAG rules w₁ hw₁, actP_evalRAAG rules w₂ hw₂]

lemma actP_one (rules : List ProgRule) (st : VHat rules) :
    actP rules 1 (one_mem _) st = st := by
  exact actP_evalRAAG rules [] (by simp) st

lemma actP_inv (rules : List ProgRule) {g : Matrix.GeneralLinearGroup Idx ℤ}
    (hg : g ∈ Pgrp) (st : VHat rules) :
    actP rules g⁻¹ (inv_mem hg) (actP rules g hg st) = st := by
  rw [← actP_mul rules hg (inv_mem hg)]
  exact (actP_congr rules (mul_inv_cancel g) _ (one_mem _) st).trans (actP_one rules st)

/-! ### Powers of generators, `z_i`, `w_j`, and their exact action on `(f, o, 1)` -/

lemma actP_genGL (rules : List ProgRule) (v : Gen5) (hv : v ≠ 4) (st : VHat rules) :
    actP rules (genGL v) (genGL_mem_P hv) st = actLetter rules (v, true) hv st := by
  have heq : genGL v = evalRAAG [(v, true)] := by simp [evalRAAG, evalLetter]
  simpa [heq, actWord] using actP_evalRAAG rules [(v, true)] (by simp [hv]) st

lemma actP_genGL_inv (rules : List ProgRule) (v : Gen5) (hv : v ≠ 4) (st : VHat rules) :
    actP rules (genGL v)⁻¹ (inv_mem (genGL_mem_P hv)) st = actLetter rules (v, false) hv st := by
  have heq : (genGL v)⁻¹ = evalRAAG [(v, false)] := by simp [evalRAAG, evalLetter]
  simpa [heq, actWord] using actP_evalRAAG rules [(v, false)] (by simp [hv]) st

lemma actLetter_mkVHat_of_dom (rules : List ProgRule) (l : RLetter) (hl : l.1 ≠ 4)
    (f : FGrp rules.length) (y : VY rules) (hd : domY rules l.1 y) :
    actLetter rules l hl (mkVHat rules f y) =
      mkVHat rules (f * cocycle rules l y) (stepY rules l y) := by
  obtain ⟨hf, hy, hg⟩ := actLetter_pos rules l hl (mkVHat rules f y) ⟨hd, one_mem _⟩
  exact vHat_ext hf hy hg

lemma actP_a_zpow (rules : List ProgRule) (k : ℤ) (f : FGrp rules.length) (n y : ℤ) :
    actP rules (genGL 0 ^ k) (zpow_mem (genGL_mem_P (by decide)) k) (mkVHat rules f (inA rules n y)) =
      mkVHat rules f (inA rules n (y + k)) := by
  have h0P : genGL 0 ∈ Pgrp := genGL_mem_P (by decide)
  induction k using Int.induction_on with
  | zero => simp [actP_one]
  | succ m ih =>
    calc actP rules (genGL 0 ^ ((m : ℤ) + 1)) _ (mkVHat rules f (inA rules n y))
        = actP rules (genGL 0 ^ (m : ℤ) * genGL 0) (mul_mem (zpow_mem h0P (m : ℤ)) h0P) _ :=
            actP_congr rules (by rw [zpow_add, zpow_one]) _ _ _
      _ = actP rules (genGL 0) h0P (mkVHat rules f (inA rules n (y + m))) := by
            rw [actP_mul rules (zpow_mem h0P (m : ℤ)) h0P, ih]
      _ = mkVHat rules f (inA rules n (y + ((m : ℤ) + 1))) := by
            rw [actP_genGL rules (v := 0) (by decide),
              actLetter_mkVHat_of_dom rules (0, true) (by decide) f _ ((domY_zero_iff rules _).mpr ⟨_, _, rfl⟩),
              stepY_a_inA, cocycle_a, mul_one]
            simp only [↓reduceIte]; congr 2; ring
  | pred m ih =>
    calc actP rules (genGL 0 ^ (-(m : ℤ) - 1)) _ (mkVHat rules f (inA rules n y))
        = actP rules (genGL 0 ^ (-(m : ℤ)) * (genGL 0)⁻¹) (mul_mem (zpow_mem h0P (-(m : ℤ))) (inv_mem h0P)) _ :=
            actP_congr rules (by rw [sub_eq_add_neg, zpow_add, zpow_neg_one]) _ _ _
      _ = actP rules (genGL 0)⁻¹ (inv_mem h0P) (mkVHat rules f (inA rules n (y + -m))) := by
            rw [actP_mul rules (zpow_mem h0P (-(m : ℤ))) (inv_mem h0P), ih]
      _ = mkVHat rules f (inA rules n (y + (-(m : ℤ) - 1))) := by
            rw [actP_genGL_inv rules (v := 0) (by decide),
              actLetter_mkVHat_of_dom rules (0, false) (by decide) f _ ((domY_zero_iff rules _).mpr ⟨_, _, rfl⟩),
              stepY_a_inA, cocycle_a, mul_one]
            simp only [Bool.false_eq_true, ↓reduceIte]; congr 2; ring

lemma actP_b_zpow_inA (rules : List ProgRule) (k : ℤ) (f : FGrp rules.length) (n y : ℤ) :
    actP rules (genGL 1 ^ k) (zpow_mem (genGL_mem_P (by decide)) k) (mkVHat rules f (inA rules n y)) =
      mkVHat rules f (inA rules (n + k) y) := by
  have h1P : genGL 1 ∈ Pgrp := genGL_mem_P (by decide)
  have hdom : ∀ m : ℤ, domY rules 1 (inA rules m y) := fun m => by
    by_cases h : 0 ≤ y ∧ y ≤ rules.length <;> simp [inA, domY, h]
  induction k using Int.induction_on with
  | zero => simp [actP_one]
  | succ m ih =>
    calc actP rules (genGL 1 ^ ((m : ℤ) + 1)) _ (mkVHat rules f (inA rules n y))
        = actP rules (genGL 1 ^ (m : ℤ) * genGL 1) (mul_mem (zpow_mem h1P (m : ℤ)) h1P) _ :=
            actP_congr rules (by rw [zpow_add, zpow_one]) _ _ _
      _ = actP rules (genGL 1) h1P (mkVHat rules f (inA rules (n + m) y)) := by
            rw [actP_mul rules (zpow_mem h1P (m : ℤ)) h1P, ih]
      _ = mkVHat rules f (inA rules (n + ((m : ℤ) + 1)) y) := by
            rw [actP_genGL rules (v := 1) (by decide),
              actLetter_mkVHat_of_dom rules (1, true) (by decide) f _ (hdom _),
              stepY_b_inA, cocycle_b, mul_one]
            simp only [↓reduceIte]; congr 2; ring
  | pred m ih =>
    calc actP rules (genGL 1 ^ (-(m : ℤ) - 1)) _ (mkVHat rules f (inA rules n y))
        = actP rules (genGL 1 ^ (-(m : ℤ)) * (genGL 1)⁻¹) (mul_mem (zpow_mem h1P (-(m : ℤ))) (inv_mem h1P)) _ :=
            actP_congr rules (by rw [sub_eq_add_neg, zpow_add, zpow_neg_one]) _ _ _
      _ = actP rules (genGL 1)⁻¹ (inv_mem h1P) (mkVHat rules f (inA rules (n + -m) y)) := by
            rw [actP_mul rules (zpow_mem h1P (-(m : ℤ))) (inv_mem h1P), ih]
      _ = mkVHat rules f (inA rules (n + (-(m : ℤ) - 1)) y) := by
            rw [actP_genGL_inv rules (v := 1) (by decide),
              actLetter_mkVHat_of_dom rules (1, false) (by decide) f _ (hdom _),
              stepY_b_inA, cocycle_b, mul_one]
            simp only [Bool.false_eq_true, ↓reduceIte]; congr 2; ring

lemma actP_b_zpow_inCyl (rules : List ProgRule) (k : ℤ) (f : FGrp rules.length)
    (i : Fin (rules.length + 1)) (x y : ℤ) :
    actP rules (genGL 1 ^ k) (zpow_mem (genGL_mem_P (by decide)) k) (mkVHat rules f (inCyl rules i x y)) =
      mkVHat rules f (inCyl rules i (x + k) y) := by
  have h1P : genGL 1 ∈ Pgrp := genGL_mem_P (by decide)
  have hdom : ∀ m : ℤ, domY rules 1 (inCyl rules i m y) := fun m => by simp [inCyl, domY]
  induction k using Int.induction_on with
  | zero => simp [actP_one]
  | succ m ih =>
    calc actP rules (genGL 1 ^ ((m : ℤ) + 1)) _ (mkVHat rules f (inCyl rules i x y))
        = actP rules (genGL 1 ^ (m : ℤ) * genGL 1) (mul_mem (zpow_mem h1P (m : ℤ)) h1P) _ :=
            actP_congr rules (by rw [zpow_add, zpow_one]) _ _ _
      _ = actP rules (genGL 1) h1P (mkVHat rules f (inCyl rules i (x + m) y)) := by
            rw [actP_mul rules (zpow_mem h1P (m : ℤ)) h1P, ih]
      _ = mkVHat rules f (inCyl rules i (x + ((m : ℤ) + 1)) y) := by
            rw [actP_genGL rules (v := 1) (by decide),
              actLetter_mkVHat_of_dom rules (1, true) (by decide) f _ (hdom _),
              stepY_b_inCyl, cocycle_b, mul_one]
            simp only [↓reduceIte]; congr 2; ring
  | pred m ih =>
    calc actP rules (genGL 1 ^ (-(m : ℤ) - 1)) _ (mkVHat rules f (inCyl rules i x y))
        = actP rules (genGL 1 ^ (-(m : ℤ)) * (genGL 1)⁻¹) (mul_mem (zpow_mem h1P (-(m : ℤ))) (inv_mem h1P)) _ :=
            actP_congr rules (by rw [sub_eq_add_neg, zpow_add, zpow_neg_one]) _ _ _
      _ = actP rules (genGL 1)⁻¹ (inv_mem h1P) (mkVHat rules f (inCyl rules i (x + -m) y)) := by
            rw [actP_mul rules (zpow_mem h1P (-(m : ℤ))) (inv_mem h1P), ih]
      _ = mkVHat rules f (inCyl rules i (x + (-(m : ℤ) - 1)) y) := by
            rw [actP_genGL_inv rules (v := 1) (by decide),
              actLetter_mkVHat_of_dom rules (1, false) (by decide) f _ (hdom _),
              stepY_b_inCyl, cocycle_b, mul_one]
            simp only [Bool.false_eq_true, ↓reduceIte]; congr 2; ring

lemma actP_c_zpow_inCyl (rules : List ProgRule) (k : ℤ) (f : FGrp rules.length)
    (i : Fin (rules.length + 1)) (x y : ℤ) :
    actP rules (genGL 2 ^ k) (zpow_mem (genGL_mem_P (by decide)) k) (mkVHat rules f (inCyl rules i x y)) =
      mkVHat rules (f * (psiCyl rules i y)⁻¹ * psiCyl rules i (y + k)) (inCyl rules i x (y + k)) := by
  have h2P : genGL 2 ∈ Pgrp := genGL_mem_P (by decide)
  have hdom : ∀ m : ℤ, domY rules 2 (inCyl rules i x m) := fun m => by simp [inCyl, domY]
  induction k using Int.induction_on with
  | zero => simp [actP_one, mul_assoc]
  | succ m ih =>
    calc actP rules (genGL 2 ^ ((m : ℤ) + 1)) _ (mkVHat rules f (inCyl rules i x y))
        = actP rules (genGL 2 ^ (m : ℤ) * genGL 2) (mul_mem (zpow_mem h2P (m : ℤ)) h2P) _ :=
            actP_congr rules (by rw [zpow_add, zpow_one]) _ _ _
      _ = actP rules (genGL 2) h2P
            (mkVHat rules (f * (psiCyl rules i y)⁻¹ * psiCyl rules i (y + m)) (inCyl rules i x (y + m))) := by
            rw [actP_mul rules (zpow_mem h2P (m : ℤ)) h2P, ih]
      _ = mkVHat rules (f * (psiCyl rules i y)⁻¹ * psiCyl rules i (y + ((m : ℤ) + 1))) (inCyl rules i x (y + ((m : ℤ) + 1))) := by
            rw [actP_genGL rules (v := 2) (by decide),
              actLetter_mkVHat_of_dom rules (2, true) (by decide) _ _ (hdom _),
              stepY_c_inCyl, cocycle_c_inCyl]
            apply vHat_ext
            · simp only [mkVHat, ↓reduceIte, mul_assoc, mul_inv_cancel_left]; congr 2; ring
            · simp only [mkVHat, ↓reduceIte]; congr 1; ring
            · rfl
  | pred m ih =>
    calc actP rules (genGL 2 ^ (-(m : ℤ) - 1)) _ (mkVHat rules f (inCyl rules i x y))
        = actP rules (genGL 2 ^ (-(m : ℤ)) * (genGL 2)⁻¹) (mul_mem (zpow_mem h2P (-(m : ℤ))) (inv_mem h2P)) _ :=
            actP_congr rules (by rw [sub_eq_add_neg, zpow_add, zpow_neg_one]) _ _ _
      _ = actP rules (genGL 2)⁻¹ (inv_mem h2P)
            (mkVHat rules (f * (psiCyl rules i y)⁻¹ * psiCyl rules i (y + -m)) (inCyl rules i x (y + -m))) := by
            rw [actP_mul rules (zpow_mem h2P (-(m : ℤ))) (inv_mem h2P), ih]
      _ = mkVHat rules (f * (psiCyl rules i y)⁻¹ * psiCyl rules i (y + (-(m : ℤ) - 1))) (inCyl rules i x (y + (-(m : ℤ) - 1))) := by
            rw [actP_genGL_inv rules (v := 2) (by decide),
              actLetter_mkVHat_of_dom rules (2, false) (by decide) _ _ (hdom _),
              stepY_c_inCyl, cocycle_c_inCyl]
            apply vHat_ext
            · simp only [mkVHat, Bool.false_eq_true, ↓reduceIte, mul_assoc, mul_inv_cancel_left]; congr 2; ring
            · simp only [mkVHat, Bool.false_eq_true, ↓reduceIte]; congr 1; ring
            · rfl

lemma actP_d_zpow_inD (rules : List ProgRule) (k : ℤ) (f : FGrp rules.length) (x m : ℤ) :
    actP rules (genGL 3 ^ k) (zpow_mem (genGL_mem_P (by decide)) k) (mkVHat rules f (inD rules x m)) =
      mkVHat rules (f * (phiD rules x m)⁻¹ * phiD rules (x + k) m) (inD rules (x + k) m) := by
  have h3P : genGL 3 ∈ Pgrp := genGL_mem_P (by decide)
  induction k using Int.induction_on with
  | zero => simp [actP_one, mul_assoc]
  | succ r ih =>
    calc actP rules (genGL 3 ^ ((r : ℤ) + 1)) _ (mkVHat rules f (inD rules x m))
        = actP rules (genGL 3 ^ (r : ℤ) * genGL 3) (mul_mem (zpow_mem h3P (r : ℤ)) h3P) _ :=
            actP_congr rules (by rw [zpow_add, zpow_one]) _ _ _
      _ = actP rules (genGL 3) h3P
            (mkVHat rules (f * (phiD rules x m)⁻¹ * phiD rules (x + r) m) (inD rules (x + r) m)) := by
            rw [actP_mul rules (zpow_mem h3P (r : ℤ)) h3P, ih]
      _ = mkVHat rules (f * (phiD rules x m)⁻¹ * phiD rules (x + ((r : ℤ) + 1)) m) (inD rules (x + ((r : ℤ) + 1)) m) := by
            rw [actP_genGL rules (v := 3) (by decide),
              actLetter_mkVHat_of_dom rules (3, true) (by decide) _ _ ((domY_three_iff rules _).mpr ⟨_, _, rfl⟩),
              stepY_d_inD, cocycle_d_inD]
            apply vHat_ext
            · simp only [mkVHat, ↓reduceIte, mul_assoc, mul_inv_cancel_left]; congr 2; ring
            · simp only [mkVHat, ↓reduceIte]; congr 1; ring
            · rfl
  | pred r ih =>
    calc actP rules (genGL 3 ^ (-(r : ℤ) - 1)) _ (mkVHat rules f (inD rules x m))
        = actP rules (genGL 3 ^ (-(r : ℤ)) * (genGL 3)⁻¹) (mul_mem (zpow_mem h3P (-(r : ℤ))) (inv_mem h3P)) _ :=
            actP_congr rules (by rw [sub_eq_add_neg, zpow_add, zpow_neg_one]) _ _ _
      _ = actP rules (genGL 3)⁻¹ (inv_mem h3P)
            (mkVHat rules (f * (phiD rules x m)⁻¹ * phiD rules (x + -r) m) (inD rules (x + -r) m)) := by
            rw [actP_mul rules (zpow_mem h3P (-(r : ℤ))) (inv_mem h3P), ih]
      _ = mkVHat rules (f * (phiD rules x m)⁻¹ * phiD rules (x + (-(r : ℤ) - 1)) m) (inD rules (x + (-(r : ℤ) - 1)) m) := by
            rw [actP_genGL_inv rules (v := 3) (by decide),
              actLetter_mkVHat_of_dom rules (3, false) (by decide) _ _ ((domY_three_iff rules _).mpr ⟨_, _, rfl⟩),
              stepY_d_inD, cocycle_d_inD]
            apply vHat_ext
            · simp only [mkVHat, Bool.false_eq_true, ↓reduceIte, mul_assoc, mul_inv_cancel_left]; congr 2; ring
            · simp only [mkVHat, Bool.false_eq_true, ↓reduceIte]; congr 1; ring
            · rfl

/-! ### Kazachkov's generators `z_i, w_j` and subgroup `U` -/

def zGL (rules : List ProgRule) (i : Fin (rules.length + 1)) : Matrix.GeneralLinearGroup Idx ℤ :=
  let ρ := allRule rules i
  genGL 0 ^ (i.val : ℤ) * (genGL 1 ^ (ρ.p : ℤ) * genGL 2 ^ (-(ρ.q : ℤ))) * genGL 0 ^ (-(i.val : ℤ))

def wGL (rules : List ProgRule) (j : Fin rules.length) : Matrix.GeneralLinearGroup Idx ℤ :=
  let ρ := rules[j]
  genGL 0 ^ ((j.val + 1 : ℕ) : ℤ) * (genGL 1 ^ ρ.α * genGL 2 ^ (-ρ.β)) * genGL 3 ^ (-((j.val + 1 : ℕ) : ℤ))

def uGen (rules : List ProgRule) : FGen rules.length → Matrix.GeneralLinearGroup Idx ℤ
  | Sum.inl i => zGL rules i
  | Sum.inr j => wGL rules j

lemma zGL_mem_P (rules : List ProgRule) (i : Fin (rules.length + 1)) : zGL rules i ∈ Pgrp := by
  unfold zGL
  exact mul_mem (mul_mem (zpow_mem (genGL_mem_P (by decide)) _)
    (mul_mem (zpow_mem (genGL_mem_P (by decide)) _) (zpow_mem (genGL_mem_P (by decide)) _)))
    (zpow_mem (genGL_mem_P (by decide)) _)

lemma wGL_mem_P (rules : List ProgRule) (j : Fin rules.length) : wGL rules j ∈ Pgrp := by
  unfold wGL
  exact mul_mem (mul_mem (zpow_mem (genGL_mem_P (by decide)) _)
    (mul_mem (zpow_mem (genGL_mem_P (by decide)) _) (zpow_mem (genGL_mem_P (by decide)) _)))
    (zpow_mem (genGL_mem_P (by decide)) _)

lemma uGen_mem_P (rules : List ProgRule) (idx : FGen rules.length) : uGen rules idx ∈ Pgrp := by
  cases idx with
  | inl i => exact zGL_mem_P rules i
  | inr j => exact wGL_mem_P rules j

def Ugrp (rules : List ProgRule) : Subgroup (Matrix.GeneralLinearGroup Idx ℤ) :=
  Subgroup.closure (Set.range (uGen rules))

lemma U_le_P (rules : List ProgRule) : Ugrp rules ≤ Pgrp := by
  rw [Ugrp, Subgroup.closure_le]
  rintro _ ⟨idx, rfl⟩
  exact uGen_mem_P rules idx

lemma actP_zGL (rules : List ProgRule) (i : Fin (rules.length + 1)) (f : FGrp rules.length) :
    actP rules (zGL rules i) (zGL_mem_P rules i) (mkVHat rules f (vPt rules 0)) =
      mkVHat rules (f * Zgen i) (vPt rules 0) := by
  let ρ := allRule rules i
  have ha0 : genGL 0 ∈ Pgrp := genGL_mem_P (by decide)
  have hb1 : genGL 1 ∈ Pgrp := genGL_mem_P (by decide)
  have hc2 : genGL 2 ∈ Pgrp := genGL_mem_P (by decide)
  unfold zGL vPt
  rw [actP_mul _ (mul_mem (zpow_mem ha0 _) (mul_mem (zpow_mem hb1 _) (zpow_mem hc2 _))) (zpow_mem ha0 _),
    actP_mul _ (zpow_mem ha0 _) (mul_mem (zpow_mem hb1 _) (zpow_mem hc2 _)),
    actP_mul _ (zpow_mem hb1 _) (zpow_mem hc2 _)]
  rw [actP_a_zpow, zero_add, inA_eq_inCyl, actP_b_zpow_inCyl, zero_add, actP_c_zpow_inCyl, zero_add]
  have hcyl : inCyl rules i (ρ.p : ℤ) (-(ρ.q : ℤ)) = inA rules 0 (i.val : ℤ) := by
    rw [inA_eq_inCyl, inCyl, inCyl]
    congr 1; rw [cylNorm_eq_iff]; exact ⟨1, by ring, by ring⟩
  have hpsi0 : psiCyl rules i 0 = 1 := by simp [psiCyl]
  have hpsiq : psiCyl rules i (-(ρ.q : ℤ)) = Zgen i := by
    have hqne : (ρ.q : ℤ) ≠ 0 := ne_of_gt (Int.natCast_pos.mpr ρ.hq)
    change Zgen i ^ (-(-(ρ.q : ℤ) / (ρ.q : ℤ))) = Zgen i
    rw [Int.neg_ediv_of_dvd (dvd_refl _), Int.ediv_self hqne, neg_neg, zpow_one]
  rw [hcyl, hpsi0, inv_one, mul_one, hpsiq, actP_a_zpow]
  simp

lemma actP_wGL (rules : List ProgRule) (j : Fin rules.length) (f : FGrp rules.length) :
    actP rules (wGL rules j) (wGL_mem_P rules j) (mkVHat rules f (vPt rules 0)) =
      mkVHat rules (f * Wgen j) (vPt rules 0) := by
  let i : Fin (rules.length + 1) := j.succ
  have hρ : allRule rules i = rules[j] := rfl
  have hival : (i.val : ℤ) = ((j.val + 1 : ℕ) : ℤ) := rfl
  have ha0 : genGL 0 ∈ Pgrp := genGL_mem_P (by decide)
  have hb1 : genGL 1 ∈ Pgrp := genGL_mem_P (by decide)
  have hc2 : genGL 2 ∈ Pgrp := genGL_mem_P (by decide)
  have hd3 : genGL 3 ∈ Pgrp := genGL_mem_P (by decide)
  unfold wGL vPt
  rw [actP_mul _ (mul_mem (zpow_mem ha0 _) (mul_mem (zpow_mem hb1 _) (zpow_mem hc2 _))) (zpow_mem hd3 _),
    actP_mul _ (zpow_mem ha0 _) (mul_mem (zpow_mem hb1 _) (zpow_mem hc2 _)),
    actP_mul _ (zpow_mem hb1 _) (zpow_mem hc2 _)]
  rw [actP_a_zpow, zero_add, ← hival, inA_eq_inCyl, actP_b_zpow_inCyl, zero_add,
    actP_c_zpow_inCyl, zero_add]
  have hcyl : inCyl rules i rules[j].α (-rules[j].β) = inD rules (i.val : ℤ) 0 := by
    rw [inD_eq_inCyl, hρ, zero_sub]
  have hpsi0 : psiCyl rules i 0 = 1 := by simp [psiCyl]
  rw [hcyl, hpsi0, inv_one, mul_one, actP_d_zpow_inD]
  have h0 : (i.val : ℤ) + -(i.val : ℤ) = 0 := by ring
  rw [h0, ← vPt_eq_inD]
  have hphi0 : phiD rules 0 0 = 1 := by
    have h0' : (0 : ℤ) ≤ 0 ∧ (0 : ℤ) ≤ rules.length := ⟨le_refl _, Int.natCast_nonneg _⟩
    simp only [phiD, dif_pos h0', Int.toNat_zero]
    change psiCyl rules ⟨0, Nat.zero_lt_succ _⟩ 0 = 1
    simp [psiCyl]
  have hphii : phiD rules (i.val : ℤ) 0 = (Wgen j)⁻¹ * psiCyl rules i (-rules[j].β) := by
    have hi' : (0 : ℤ) ≤ (i.val : ℤ) ∧ (i.val : ℤ) ≤ rules.length := ⟨Int.natCast_nonneg _, by omega⟩
    simp only [phiD, dif_pos hi', Int.toNat_natCast]
    change (Wgen j)⁻¹ * psiCyl rules i (0 - (allRule rules i).β) = _
    rw [zero_sub, hρ]
  rw [hphi0, mul_one, hphii, mul_inv_rev, inv_inv, ← mul_assoc, mul_assoc f, mul_inv_cancel, mul_one]
  rfl

lemma uGen_lift_mem_U (rules : List ProgRule) (w : FGrp rules.length) :
    FreeGroup.lift (uGen rules) w ∈ Ugrp rules := by
  induction w using FreeGroup.induction_on with
  | C1 => exact one_mem _
  | of x =>
    rw [show FreeGroup.lift (uGen rules) (FreeGroup.of x) = uGen rules x by simp]
    exact Subgroup.subset_closure ⟨x, rfl⟩
  | inv_of x =>
    rw [map_inv, show FreeGroup.lift (uGen rules) (FreeGroup.of x) = uGen rules x by simp]
    exact inv_mem (Subgroup.subset_closure ⟨x, rfl⟩)
  | mul x y ihx ihy => rw [map_mul]; exact mul_mem ihx ihy

/-- Exact action of `FreeGroup.lift (uGen rules)` on `(f, v_0, 1)`. -/
lemma actP_uGen_lift (rules : List ProgRule) (w : FGrp rules.length) (f : FGrp rules.length) :
    actP rules (FreeGroup.lift (uGen rules) w) (U_le_P rules (uGen_lift_mem_U rules w))
      (mkVHat rules f (vPt rules 0)) =
    mkVHat rules (f * w) (vPt rules 0) := by
  induction w using FreeGroup.induction_on generalizing f with
  | C1 => simp [actP_one]
  | of x =>
    cases x with
    | inl i => simpa [uGen, Zgen] using actP_zGL rules i f
    | inr j => simpa [uGen, Wgen] using actP_wGL rules j f
  | inv_of x =>
    have hgen := uGen_mem_P rules x
    have hfw : actP rules (uGen rules x) hgen (mkVHat rules (f * (FreeGroup.of x)⁻¹) (vPt rules 0)) =
        mkVHat rules f (vPt rules 0) := by
      cases x with
      | inl i => simpa [uGen, Zgen, mul_assoc] using actP_zGL rules i (f * (Zgen i)⁻¹)
      | inr j => simpa [uGen, Wgen, mul_assoc] using actP_wGL rules j (f * (Wgen j)⁻¹)
    have hinv := actP_inv rules hgen (mkVHat rules (f * (FreeGroup.of x)⁻¹) (vPt rules 0))
    rw [hfw] at hinv
    simpa [map_inv] using hinv
  | mul x y ihx ihy =>
    simp only [map_mul]
    rw [actP_mul _ (U_le_P rules (uGen_lift_mem_U rules x)) (U_le_P rules (uGen_lift_mem_U rules y)),
      ihx, ihy, mul_assoc]

/-- Theorem (A): `FreeGroup.lift (uGen rules)` is INJECTIVE, so `U ≅ F_{2r+1}` is free! -/
theorem uGen_free_injective (rules : List ProgRule) :
    Function.Injective (FreeGroup.lift (uGen rules)) := by
  intro w₁ w₂ heq
  have h1 := actP_uGen_lift rules w₁ 1
  have h2 := actP_uGen_lift rules w₂ 1
  have h12 : mkVHat rules (1 * w₁) (vPt rules 0) = mkVHat rules (1 * w₂) (vPt rules 0) := by
    rw [← h1, ← h2]; congr 1
  simpa [mkVHat] using congrArg VHat.f h12

lemma mem_Ugrp_iff_range (rules : List ProgRule) (u : Matrix.GeneralLinearGroup Idx ℤ) :
    u ∈ Ugrp rules ↔ u ∈ (FreeGroup.lift (uGen rules)).range := by
  rw [MonoidHom.range_eq_map, ← FreeGroup.closure_range_of, MonoidHom.map_closure,
    ← Set.range_comp]
  have : (FreeGroup.lift (uGen rules) ∘ FreeGroup.of) = uGen rules := by
    funext x; simp
  rw [this]; rfl

lemma actP_U_fixes_v0 (rules : List ProgRule) {u : Matrix.GeneralLinearGroup Idx ℤ}
    (hu : u ∈ Ugrp rules) :
    ∃ f : FGrp rules.length,
      actP rules u (U_le_P rules hu) (mkVHat rules 1 (vPt rules 0)) =
        mkVHat rules f (vPt rules 0) := by
  obtain ⟨w, rfl⟩ := (mem_Ugrp_iff_range rules u).mp hu
  exact ⟨1 * w, actP_uGen_lift rules w 1⟩

/-! ### No-excursion lemma for freely reduced `(a, d)`-words and Double Cosets -/

/-- A list of `(a, d)`-letters is freely reduced iff no adjacent letters are inverses. -/
def ADWord (w : List RLetter) : Prop :=
  (∀ l ∈ w, inL l.1) ∧ w.IsChain (fun a b => b ≠ invL a)

lemma adWord_reduced {w : List RLetter} (hw : ADWord w) : RAAGReduced w := by
  obtain ⟨hL, hch⟩ := hw
  induction w with
  | nil => trivial
  | cons a u ih =>
    have haL : inL a.1 := hL a List.mem_cons_self
    have huL : ∀ m ∈ u, inL m.1 := fun m hm => hL m (List.mem_cons_of_mem a hm)
    refine ⟨?_, ih huL (List.IsChain.tail hch)⟩
    cases u with
    | nil => simp [RAAGCanMoveLeft]
    | cons b v =>
      rw [List.isChain_cons_cons] at hch
      rintro (heq | ⟨hadj, _⟩)
      · exact hch.1 heq
      · have hbL : inL b.1 := huL b List.mem_cons_self
        rcases haL with ha | ha <;> rcases hbL with hb | hb <;>
          simp [invL, ha, hb, adj5] at hadj

lemma isChain_of_raagReduced : ∀ {w : List RLetter}, RAAGReduced w → w.IsChain (fun a b => b ≠ invL a)
  | [], _ => List.isChain_nil
  | [_], _ => List.isChain_singleton _
  | a :: b :: v, hred =>
    List.isChain_cons_cons.mpr ⟨fun hb => hred.1 (by rw [hb]; exact Or.inl rfl),
      isChain_of_raagReduced hred.2⟩

lemma exists_adWord {ℓ : Matrix.GeneralLinearGroup Idx ℤ} (hℓ : ℓ ∈ Lgrp) :
    ∃ w : List RLetter, ADWord w ∧ evalRAAG w = ℓ := by
  obtain ⟨w0, hw0, rfl⟩ := mem_subG_iff_exists_word.mp hℓ
  exact ⟨reduceRAAG w0, ⟨fun l hl => hw0 l ((reduceRAAG_sublist w0).subset hl),
    isChain_of_raagReduced (reduceRAAG_reduced w0)⟩, reduceRAAG_eval w0⟩

/-- Once an `ADWord` leaves `g = 1`, `g` stays a non-empty `ADWord` with its last letter matching! -/
lemma adWord_excursion_stays_out (rules : List ProgRule) :
    ∀ (w : List RLetter) (hw : ADWord w) (st : VHat rules)
      (u : List RLetter), ADWord u → u ≠ [] → st.g = evalRAAG u →
      (∀ last_u first_w, u.getLast? = some last_u → w.head? = some first_w → first_w ≠ invL last_u) →
      (actWord rules w (fun l hl => by rcases hw.1 l hl with h | h <;> simp [h]) st).g ≠ 1 := by
  intro w
  induction w with
  | nil =>
    intro _ st u hu hu_ne hst _
    simp only [actWord, hst]
    intro h1
    exact hu_ne (raag_reduced_eq_one (adWord_reduced hu) h1)
  | cons x rest ih =>
    intro hw st u hu hu_ne hst hlink
    have hxL : inL x.1 := hw.1 x List.mem_cons_self
    have hx4 : x.1 ≠ 4 := by rcases hxL with h | h <;> simp [h]
    have hnot : ¬ (domY rules x.1 st.y ∧ st.g ∈ LkGrp x.1) := by
      rintro ⟨hdom, hlk⟩
      have hu_red := adWord_reduced hu
      have hall := (mem_subG_iff_reduced hu_red).mp (hst ▸ hlk)
      cases u with
      | nil => exact hu_ne rfl
      | cons a tl =>
        have ha_lk := (hall a List.mem_cons_self).1
        have haL := hu.1 a List.mem_cons_self
        rcases hxL with hx | hx <;> rcases haL with ha | ha <;>
          simp [hx, ha, adj5] at ha_lk
    have hg_step := (actLetter_neg rules x hx4 st hnot).2.2
    simp only [actWord]
    have hu'_ad : ADWord (u ++ [x]) := by
      refine ⟨fun l hl => by
        rcases List.mem_append.mp hl with h | h
        · exact hu.1 l h
        · simpa using (List.mem_singleton.mp h) ▸ hxL, ?_⟩
      have hlast := hlink (u.getLast hu_ne) x (List.getLast?_eq_some_getLast hu_ne) rfl
      exact List.IsChain.append hu.2 (List.isChain_singleton x) (fun a ha b hb => by
        rw [List.getLast?_eq_some_getLast hu_ne] at ha; cases ha; cases hb; exact hlast)
    have hg_eq : (actLetter rules x hx4 st).g = evalRAAG (u ++ [x]) := by
      rw [hg_step, hst, evalRAAG_append]; simp [evalRAAG]
    have hrest_ad : ADWord rest :=
      ⟨fun l hl => hw.1 l (List.mem_cons_of_mem x hl), List.IsChain.tail hw.2⟩
    refine ih hrest_ad (actLetter rules x hx4 st) (u ++ [x]) hu'_ad (by simp) hg_eq ?_
    intro lu fw hlu hfw
    simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil x []),
      List.getLast?_singleton, Option.some.injEq] at hlu
    subst hlu
    cases rest with
    | nil => cases hfw
    | cons y ys =>
      cases hfw
      exact (List.isChain_cons_cons.mp hw.2).1

/-- No-excursion lemma: if `ADWord w` sends `(f, y, 1)` to a state with `g = 1`, EVERY step stays in `domY`! -/
def ValidADPath (rules : List ProgRule) : List RLetter → VY rules → VY rules → Prop
  | [], y₁, y₂ => y₁ = y₂
  | l :: rest, y₁, y₂ => domY rules l.1 y₁ ∧ ValidADPath rules rest (stepY rules l y₁) y₂

lemma adWord_stay_in_Y (rules : List ProgRule) :
    ∀ (w : List RLetter) (hw : ADWord w) (f : FGrp rules.length) (y : VY rules),
      (actWord rules w (fun l hl => by rcases hw.1 l hl with h | h <;> simp [h]) (mkVHat rules f y)).g = 1 →
      ValidADPath rules w y
        (actWord rules w (fun l hl => by rcases hw.1 l hl with h | h <;> simp [h]) (mkVHat rules f y)).y := by
  intro w
  induction w with
  | nil => intro _ _ _ _; rfl
  | cons x rest ih =>
    intro hw f y hg1
    have hxL : inL x.1 := hw.1 x List.mem_cons_self
    have hx4 : x.1 ≠ 4 := by rcases hxL with h | h <;> simp [h]
    have hrest_ad : ADWord rest :=
      ⟨fun l hl => hw.1 l (List.mem_cons_of_mem x hl), List.IsChain.tail hw.2⟩
    by_cases hdom : domY rules x.1 y
    · have hst := actLetter_mkVHat_of_dom rules x hx4 f y hdom
      simp only [actWord, hst] at hg1 ⊢
      exact ⟨hdom, ih hrest_ad _ _ hg1⟩
    · exfalso
      have hnot : ¬ (domY rules x.1 y ∧ (1 : Matrix.GeneralLinearGroup Idx ℤ) ∈ LkGrp x.1) :=
        fun h => hdom h.1
      have hst : (actLetter rules x hx4 (mkVHat rules f y)).g = evalRAAG [x] := by
        rw [(actLetter_neg rules x hx4 (mkVHat rules f y) hnot).2.2]
        simp [mkVHat, evalRAAG]
      have hcontra := adWord_excursion_stays_out rules rest hrest_ad
        (actLetter rules x hx4 (mkVHat rules f y)) [x]
        ⟨by simp [hxL], List.isChain_singleton x⟩ (by simp) hst (fun lu fw hlu hfw => by
          cases hlu
          cases rest with
          | nil => cases hfw
          | cons z zs => cases hfw; exact (List.isChain_cons_cons.mp hw.2).1)
      exact hcontra (by simpa [actWord] using hg1)

/-! ### Tracking `(a, d)`-paths inside `V(Y)`: Double Cosets and `U_t ∩ L = {1}` -/

/-- The integer index of a vertex in `Π_A ∪ Π_D`: `n` on `λ_n` (`inA n k`), `m` on `μ_m` (`inD x m`). -/
lemma validADPath_inA_or_inD (rules : List ProgRule) :
    ∀ (w : List RLetter), (∀ l ∈ w, inL l.1) → ∀ (y₁ y₂ : VY rules),
      ValidADPath rules w y₁ y₂ →
      ∀ n₁ n₂ : ℤ,
        ((∃ k, y₁ = inA rules n₁ k) ∨ (∃ x, y₁ = inD rules x n₁)) →
        ((∃ k, y₂ = inA rules n₂ k) ∨ (∃ x, y₂ = inD rules x n₂)) →
        RuleEquiv rules n₁ n₂ := by
  intro w
  induction w with
  | nil =>
    intro _ y₁ y₂ hp n₁ n₂ h₁ h₂
    subst hp
    rcases h₁ with ⟨k₁, rfl⟩ | ⟨x₁, rfl⟩ <;> rcases h₂ with ⟨k₂, heq⟩ | ⟨x₂, heq⟩
    · obtain ⟨rfl, _⟩ := inA_inj heq; exact Relation.ReflTransGen.refl
    · obtain ⟨i, _, _, k, hn1, hn2⟩ := (inA_eq_inD_iff rules n₁ k₁ x₂ n₂).mp heq
      rcases i with ⟨_ | j, hj⟩
      · simp [allRule] at hn1 hn2; rw [hn1, hn2]; exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.single ⟨⟨j, by omega⟩, k, Or.inl ⟨hn1, hn2⟩⟩
    · obtain ⟨i, _, _, k, hn2, hn1⟩ := (inA_eq_inD_iff rules n₂ k₂ x₁ n₁).mp heq.symm
      rcases i with ⟨_ | j, hj⟩
      · simp [allRule] at hn1 hn2; rw [hn1, hn2]; exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.single ⟨⟨j, by omega⟩, k, Or.inr ⟨hn2, hn1⟩⟩
    · obtain ⟨_, rfl⟩ := inD_inj heq; exact Relation.ReflTransGen.refl
  | cons l rest ih =>
    intro hw y₁ y₂ ⟨hdom, hrest⟩ n₁ n₂ h₁ h₂
    have hlL := hw l List.mem_cons_self
    rcases hlL with hl0 | hl3
    · -- `l` is `a^{±1}`, so `y₁ = inA n' k'`!
      obtain ⟨n', k', hy₁⟩ := (domY_zero_iff rules y₁).mp (hl0 ▸ hdom)
      have hstep1 : RuleEquiv rules n₁ n' := by
        rcases h₁ with ⟨k₁, heq⟩ | ⟨x₁, heq⟩
        · obtain ⟨rfl, _⟩ := inA_inj (heq.symm.trans hy₁); exact Relation.ReflTransGen.refl
        · obtain ⟨i, _, _, k, hn', hn1⟩ := (inA_eq_inD_iff rules n' k' x₁ n₁).mp (hy₁.symm.trans heq)
          rcases i with ⟨_ | j, hj⟩
          · simp [allRule] at hn' hn1; rw [hn1, hn']; exact Relation.ReflTransGen.refl
          · exact Relation.ReflTransGen.single ⟨⟨j, by omega⟩, k, Or.inr ⟨hn', hn1⟩⟩
      have hy1' : stepY rules l y₁ = inA rules n' (k' + if l.2 then 1 else -1) := by
        rw [hy₁]; rcases l with ⟨v, b⟩; simp only at hl0; subst hl0; exact stepY_a_inA rules b n' k'
      exact hstep1.trans (ih (fun m hm => hw m (List.mem_cons_of_mem l hm)) _ _ hrest n' n₂
        (Or.inl ⟨_, hy1'⟩) h₂)
    · -- `l` is `d^{±1}`, so `y₁ = inD x' m'`!
      obtain ⟨x', m', hy₁⟩ := (domY_three_iff rules y₁).mp (hl3 ▸ hdom)
      have hstep1 : RuleEquiv rules n₁ m' := by
        rcases h₁ with ⟨k₁, heq⟩ | ⟨x₁, heq⟩
        · obtain ⟨i, _, _, k, hn1, hm'⟩ := (inA_eq_inD_iff rules n₁ k₁ x' m').mp (heq.symm.trans hy₁)
          rcases i with ⟨_ | j, hj⟩
          · simp [allRule] at hn1 hm'; rw [hn1, hm']; exact Relation.ReflTransGen.refl
          · exact Relation.ReflTransGen.single ⟨⟨j, by omega⟩, k, Or.inl ⟨hn1, hm'⟩⟩
        · obtain ⟨_, rfl⟩ := inD_inj (heq.symm.trans hy₁); exact Relation.ReflTransGen.refl
      have hy1' : stepY rules l y₁ = inD rules (x' + if l.2 then 1 else -1) m' := by
        rw [hy₁]; rcases l with ⟨v, b⟩; simp only at hl3; subst hl3; exact stepY_d_inD rules b x' m'
      exact hstep1.trans (ih (fun m hm => hw m (List.mem_cons_of_mem l hm)) _ _ hrest m' n₂
        (Or.inr ⟨_, hy1'⟩) h₂)

/-- Forward direction: a single `RuleStep` gives a double-coset identity `b^n * a^(j+1) * d^-(j+1) ∈ U * b^m`! -/
lemma double_coset_of_ruleStep (rules : List ProgRule) {n m : ℤ} (h : RuleStep rules n m) :
    ∃ u ∈ Ugrp rules, ∃ ℓ ∈ Lgrp, u * genGL 1 ^ n * ℓ = genGL 1 ^ m := by
  have hfwd : ∀ (j : Fin rules.length) (k : ℤ),
      let ρ := rules[j]
      ∃ u ∈ Ugrp rules, ∃ ℓ ∈ Lgrp,
        u * genGL 1 ^ (ρ.α + (ρ.p : ℤ) * k) * ℓ = genGL 1 ^ (ρ.β + (ρ.q : ℤ) * k) := by
    intro j k
    let ρ := rules[j]
    let i : Fin (rules.length + 1) := j.succ
    let a := genGL 0; let b := genGL 1; let c := genGL 2; let d := genGL 3
    let s : ℤ := ((j.val + 1 : ℕ) : ℤ)
    let n : ℤ := ρ.α + (ρ.p : ℤ) * k
    let m : ℤ := ρ.β + (ρ.q : ℤ) * k
    have hab : Commute a b := genGL_comm (by decide)
    have hbc : Commute b c := genGL_comm (by decide)
    have hcd : Commute c d := genGL_comm (by decide)
    have hab_z : ∀ x y : ℤ, a ^ x * b ^ y = b ^ y * a ^ x := fun x y => (hab.zpow_left x).zpow_right y
    have hbc_z : ∀ x y : ℤ, b ^ x * c ^ y = c ^ y * b ^ x := fun x y => (hbc.zpow_left x).zpow_right y
    have hcd_z : ∀ x y : ℤ, c ^ x * d ^ y = d ^ y * c ^ x := fun x y => (hcd.zpow_left x).zpow_right y
    have hz0 : zGL rules ⟨0, Nat.zero_lt_succ _⟩ = b * c⁻¹ := by
      simp [zGL, allRule, b, c]
    have hz0_pow : zGL rules ⟨0, Nat.zero_lt_succ _⟩ ^ m = b ^ m * c ^ (-m) := by
      rw [hz0, (hbc.inv_right).mul_zpow, inv_zpow, ← zpow_neg]
    have hzs : zGL rules i = a ^ s * (b ^ (ρ.p : ℤ) * c ^ (-(ρ.q : ℤ))) * a ^ (-s) := rfl
    have hzs_pow : zGL rules i ^ (-k) = a ^ s * (b ^ (-(ρ.p : ℤ) * k) * c ^ ((ρ.q : ℤ) * k)) * a ^ (-s) := by
      rw [hzs, show a ^ (-s) = (a ^ s)⁻¹ from zpow_neg a s, conj_zpow,
        ((hbc.zpow_left (ρ.p : ℤ)).zpow_right (-(ρ.q : ℤ))).mul_zpow, ← zpow_mul, ← zpow_mul]
      congr 2; congr 1
      · congr 1; ring
      · congr 1; ring
    have hws_inv : (wGL rules j)⁻¹ = d ^ s * c ^ ρ.β * b ^ (-ρ.α) * a ^ (-s) := by
      dsimp only [ρ]
      simp only [wGL, a, b, c, d, s, mul_inv_rev, ← zpow_neg, neg_neg, mul_assoc]
    have hz_mem : ∀ idx : Fin (rules.length + 1), zGL rules idx ∈ Ugrp rules := fun idx => by
      unfold Ugrp; exact Subgroup.subset_closure ⟨Sum.inl idx, rfl⟩
    have hw_mem : ∀ idx : Fin rules.length, wGL rules idx ∈ Ugrp rules := fun idx => by
      unfold Ugrp; exact Subgroup.subset_closure ⟨Sum.inr idx, rfl⟩
    have hu_mem : zGL rules ⟨0, Nat.zero_lt_succ _⟩ ^ m * (wGL rules j)⁻¹ * zGL rules i ^ (-k) ∈ Ugrp rules :=
      mul_mem (mul_mem (zpow_mem (hz_mem ⟨0, Nat.zero_lt_succ _⟩) m) (inv_mem (hw_mem j)))
        (zpow_mem (hz_mem i) (-k))
    have ha_L : a ∈ Lgrp := by
      unfold Lgrp subG; exact Subgroup.subset_closure ⟨0, Or.inl rfl, rfl⟩
    have hd_L : d ∈ Lgrp := by
      unfold Lgrp subG; exact Subgroup.subset_closure ⟨3, Or.inr rfl, rfl⟩
    have hℓ_mem : a ^ s * d ^ (-s) ∈ Lgrp := mul_mem (zpow_mem ha_L s) (zpow_mem hd_L (-s))
    refine ⟨_, hu_mem, _, hℓ_mem, ?_⟩
    rw [hz0_pow, hws_inv, hzs_pow]
    calc b ^ m * c ^ (-m) * (d ^ s * c ^ ρ.β * b ^ (-ρ.α) * a ^ (-s)) *
          (a ^ s * (b ^ (-(ρ.p : ℤ) * k) * c ^ ((ρ.q : ℤ) * k)) * a ^ (-s)) *
          b ^ n * (a ^ s * d ^ (-s))
        = b ^ m * c ^ (-m) * d ^ s * c ^ ρ.β * b ^ (-ρ.α) *
          (a ^ (-s) * a ^ s) * (b ^ (-(ρ.p : ℤ) * k) * c ^ ((ρ.q : ℤ) * k)) *
          (a ^ (-s) * b ^ n) * a ^ s * d ^ (-s) := by simp only [mul_assoc]
      _ = b ^ m * c ^ (-m) * d ^ s * c ^ ρ.β * b ^ (-ρ.α) *
          (b ^ (-(ρ.p : ℤ) * k) * c ^ ((ρ.q : ℤ) * k)) *
          (b ^ n * a ^ (-s)) * a ^ s * d ^ (-s) := by
            rw [← zpow_add, neg_add_cancel, zpow_zero, mul_one, hab_z (-s) n]
      _ = b ^ m * c ^ (-m) * d ^ s * c ^ ρ.β *
          (b ^ (-ρ.α) * b ^ (-(ρ.p : ℤ) * k)) * (c ^ ((ρ.q : ℤ) * k) * b ^ n) *
          (a ^ (-s) * a ^ s) * d ^ (-s) := by simp only [mul_assoc]
      _ = b ^ m * c ^ (-m) * d ^ s * c ^ ρ.β *
          b ^ (-n) * (b ^ n * c ^ ((ρ.q : ℤ) * k)) * d ^ (-s) := by
            rw [← zpow_add, show -ρ.α + -(ρ.p : ℤ) * k = -n by simp [n]; ring,
              (hbc_z n ((ρ.q : ℤ) * k)).symm, ← zpow_add, neg_add_cancel, zpow_zero, mul_one]
      _ = b ^ m * c ^ (-m) * d ^ s * (c ^ ρ.β * (b ^ (-n) * b ^ n) * c ^ ((ρ.q : ℤ) * k)) * d ^ (-s) := by
            simp only [mul_assoc]
      _ = b ^ m * c ^ (-m) * (d ^ s * c ^ m) * d ^ (-s) := by
            rw [← zpow_add, neg_add_cancel, zpow_zero, mul_one, ← zpow_add,
              show ρ.β + (ρ.q : ℤ) * k = m by rfl]; simp only [mul_assoc]
      _ = b ^ m * (c ^ (-m) * c ^ m) * (d ^ s * d ^ (-s)) := by
            rw [(hcd_z m s).symm]; simp only [mul_assoc]
      _ = b ^ m := by
            rw [← zpow_add, neg_add_cancel, zpow_zero, mul_one, ← zpow_add, add_neg_cancel, zpow_zero, mul_one]
  rcases h with ⟨j, k, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact hfwd j k
  · obtain ⟨u, hu, ℓ, hℓ, heq⟩ := hfwd j k
    refine ⟨u⁻¹, inv_mem hu, ℓ⁻¹, inv_mem hℓ, ?_⟩
    rw [← heq]
    simp only [mul_assoc, inv_mul_cancel_left, mul_inv_cancel, mul_one]

/-- Theorem (B): Double-coset equivalence `U b^n L = U b^m L ↔ RuleEquiv rules n m`! -/
theorem double_coset_iff (rules : List ProgRule) (n m : ℤ) :
    (∃ u ∈ Ugrp rules, ∃ ℓ ∈ Lgrp, u * genGL 1 ^ n * ℓ = genGL 1 ^ m) ↔
      RuleEquiv rules n m := by
  constructor
  · rintro ⟨u, hu, ℓ, hℓ, heq⟩
    obtain ⟨f, hfu⟩ := actP_U_fixes_v0 rules hu
    obtain ⟨w, hw, rfl⟩ := exists_adWord hℓ
    have hbm : actP rules (genGL 1 ^ m) (zpow_mem (genGL_mem_P (by decide)) m)
        (mkVHat rules 1 (vPt rules 0)) = mkVHat rules 1 (vPt rules m) := by
      simpa [vPt] using actP_b_zpow_inA rules m 1 0 0
    have hlhs : actP rules (u * genGL 1 ^ n * evalRAAG w)
        (mul_mem (mul_mem (U_le_P rules hu) (zpow_mem (genGL_mem_P (by decide)) n)) (L_le_P hℓ))
        (mkVHat rules 1 (vPt rules 0)) =
        actWord rules w (fun l hl => by rcases hw.1 l hl with h | h <;> simp [h])
          (mkVHat rules f (vPt rules n)) := by
      rw [actP_mul rules (mul_mem (U_le_P rules hu) (zpow_mem (genGL_mem_P (by decide)) n)) (L_le_P hℓ),
        actP_mul rules (U_le_P rules hu) (zpow_mem (genGL_mem_P (by decide)) n), hfu]
      have hbn : actP rules (genGL 1 ^ n) (zpow_mem (genGL_mem_P (by decide)) n)
          (mkVHat rules f (vPt rules 0)) = mkVHat rules f (vPt rules n) := by
        simpa [vPt] using actP_b_zpow_inA rules n f 0 0
      rw [hbn, actP_evalRAAG]
    have heq_act : actWord rules w (fun l hl => by rcases hw.1 l hl with h | h <;> simp [h])
        (mkVHat rules f (vPt rules n)) = mkVHat rules 1 (vPt rules m) := by
      rw [← hlhs, ← hbm]
      exact actP_congr rules heq _ _ _
    have hg1 : (actWord rules w (fun l hl => by rcases hw.1 l hl with h | h <;> simp [h])
        (mkVHat rules f (vPt rules n))).g = 1 := by rw [heq_act]; rfl
    have hpath := adWord_stay_in_Y rules w hw f (vPt rules n) hg1
    rw [heq_act] at hpath
    exact validADPath_inA_or_inD rules w hw.1 (vPt rules n) (vPt rules m) hpath n m
      (Or.inl ⟨0, rfl⟩) (Or.inl ⟨0, rfl⟩)
  · intro h
    induction h with
    | refl => exact ⟨1, one_mem _, 1, one_mem _, by simp⟩
    | @tail b c _ hstep ih =>
      obtain ⟨u₁, hu₁, ℓ₁, hℓ₁, heq₁⟩ := ih
      obtain ⟨u₂, hu₂, ℓ₂, hℓ₂, heq₂⟩ := double_coset_of_ruleStep rules hstep
      refine ⟨u₂ * u₁, mul_mem hu₂ hu₁, ℓ₁ * ℓ₂, mul_mem hℓ₁ hℓ₂, ?_⟩
      calc u₂ * u₁ * genGL 1 ^ n * (ℓ₁ * ℓ₂)
          = u₂ * (u₁ * genGL 1 ^ n * ℓ₁) * ℓ₂ := by simp only [mul_assoc]
        _ = u₂ * genGL 1 ^ b * ℓ₂ := by rw [heq₁]
        _ = genGL 1 ^ c := heq₂

/-! ### Theorem (C): `U_t ∩ L = {1}` under `DisjointSources` and `NotInSources` -/

/-- No non-empty `ADWord` forms a closed loop at `v_t` in `V(Y)` when sources are disjoint and `t` is a sink! -/
lemma no_closed_adPath_at_sink (rules : List ProgRule) (t : ℤ)
    (hdisj : DisjointSources rules) (hsink : NotInSources rules t) :
    ∀ (w : List RLetter), ADWord w → w ≠ [] → ¬ ValidADPath rules w (vPt rules t) (vPt rules t) := by
  -- Track the invariant along a non-empty `ADWord` starting at `v_t`:
  -- Wait: Kazachkov's Proposition 6.1 proof!
  -- Every time a maximal `a`-segment ends and switches to a `d`-segment, it MUST be at `v_n` (aux vertex)!
  -- Specifically, define a state predicate `At (prevWasA : Bool) (y : VY rules)`:
  -- - After starting at `v_t`: we CANNOT move by `a^{±1}` without staying on `λ_t \ {v_t}` (where `d` is NEVER defined, since `t` is in no source progression!).
  -- - Once we move by `d^{±1}` from ANY auxiliary vertex `v_m = inD 0 m`:
  --   we move to `inD x m` with `x ≠ 0` (since no immediate backtracking `d d^{-1}`!).
  --   While continuing in `d`-direction (`x ≠ 0`, never crossing back to `0`? Wait: a `d`-segment CAN'T cross `0` without passing through `v_m`, Wait: `d` ONLY moves monotonely: either `d^k` (`k > 0`) so `x = k > 0`, or `d^{-k}` (`k > 0`) so `x = -k < 0`! In EITHER case, `x ≠ 0` throughout the entire `d`-segment!!).
  --   So a `d`-segment starting at `v_m` (`x = 0`) ends at `inD x m` with `x ≠ 0`!
  --   If it switches to an `a`-segment at `inD x m` (`x ≠ 0`), then `inD x m = inA n i` with `i = x ∈ {1..r}` (a RULE intersection on `λ_n`!).
  --   Now the `a`-segment starts at `inA n i` (`i ≥ 1`) and moves MONOTONELY (`a^k` with `k > 0`, or `a^{-k}` with `k > 0`) along `λ_n`!
  --   By `DisjointSources`, the ONLY other vertex on `λ_n` where `d` is defined is `v_n = inA n 0` (at `y = 0`)!!
  --   (Because NO OTHER rule `j' ≠ i - 1` has `n` in its source progression!!)
  --   Wait: could the `a`-segment stay on `λ_n` and switch to `d` at `v_n = inA n 0`?!
  --   YES! If it moves downward (`a^{-i}`), it reaches `v_n = inA n 0`, and switches to `d` at the auxiliary vertex `v_n`!!
  --   AND COULD IT EVER END AT `v_t` AT THE END OF AN `a`-SEGMENT?!
  --   Check: `v_t = inA t 0`. If an `a`-segment reaches `v_t`, it was moving along `λ_t`, which would mean it STARTED at a rule intersection on `λ_t` — IMPOSSIBLE by `NotInSources rules t`!!
  --   AND COULD IT EVER END AT `v_t` AT THE END OF A `d`-SEGMENT?!
  --   A `d`-segment ALWAYS starts at an auxiliary vertex `v_m = inD 0 m` and moves monotonely (`x = ±k ≠ 0`), so it NEVER ends at `x = 0` (`v_t = inD 0 t`)!!
  -- OH!! MY!! GOD!! LOOK HOW CLEAN THAT INVARIANT IS!!
  -- Just state ONE induction on `w` tracking the LAST letter `prev : RLetter`!
  -- State invariant `Inv (prev : RLetter) (y : VY rules) : Prop`:
  -- - If `prev.1 = 0` (last step was `a^{±1}`):
  --   `∃ n k, y = inA n k ∧ ((prev.2 = true ∧ (k > 0 ∧ ∀ i : Fin rules.length, ∀ c, n = rules[i].α + rules[i].p * c → (i.val + 1 : ℤ) < k)) ∨ ...)`
  -- EVEN SIMPLER!!
  -- Don't even track `prev.2` separately from `y`!
  -- Look at the ONLY 2 possible positions after taking ≥ 1 step of a reduced `ADWord` from `v_t`:
  -- Case `last = (0, b)` (we are on `λ_n` at `inA n k`, having just stepped in direction `b : Bool`):
  --   - Either we are moving AWAY from `v_n` on `λ_n` (`b = true ∧ k > 0`, or `b = false ∧ k < 0`) AND we have ALREADY passed (or never had) any rule intersection on `λ_n`!
  --     Specifically: `∀ k', (if b then k ≤ k' else k' ≤ k) → domY rules 3 (inA rules n k') → False`!
  --     (Check: if we stepped `a` from `v_t = inA t 0` (`b = true, k = 1`), since `t` is in NO source progression, `domY 3 (inA t k')` is false for ALL `k' ≥ 1`! Same for `a⁻¹` (`b = false, k = -1`): false for ALL `k' ≤ -1`!)
  --     (Check: if we switched from `d` to `a` at rule intersection `inA n i` (`i ∈ {1..r}`):
  --       - If we step `a⁺` (`b = true`): `k = i + 1 > i > 0`. For ALL `k' ≥ i + 1`, `k' ≠ 0` and `k' ≠ i`, so by `DisjointSources`, `domY 3 (inA n k')` is FALSE!!
  --       - If we step `a⁻` (`b = false`): `k = i - 1 ≥ 0`.
  --         - If `k = 0`, we are AT `v_n = inA n 0` (and note `n ≠ t` because `n` IS in a source progression!!)!
  --           Wait: if we continue `a⁻` to `k = -1 < 0`, then for all `k' ≤ -1`, `domY 3 (inA n k')` is FALSE!
  --           If we switch to `d^{±1}` at `v_n`, we enter Case `last = (3, b')`!!
  --         - If `k > 0`, then `0 < k < i`: for all `0 < k' ≤ k`, `domY 3 (inA n k')` is FALSE, and `k' = 0` IS `v_n` with `n ≠ t`!!)
  --   SO THE EXACT UNIFIED INVARIANT FOR `last = (0, b)` IS JUST:
  --     `∃ n k, y = inA n k ∧`
  --       `((∀ k', (if b then k ≤ k' else k' ≤ k) → ¬ domY rules 3 (inA rules n k'))`
  --        `∨ (b = false ∧ 0 ≤ k ∧ n ≠ t ∧ ∀ k', 0 < k' → k' ≤ k → ¬ domY rules 3 (inA rules n k')))`!!
  -- Case `last = (3, b)` (we are on `μ_m` at `inD x m`, having just stepped in direction `b : Bool`):
  --   `∃ x m, y = inD x m ∧ (if b then 0 < x else x < 0)`!!
  --
  -- CHECK THAT INVARIANT!!
  -- 1. Does EITHER case EVER allow `y = v_t = inA t 0 = inD 0 t`?!
  --    - In Case `last = (0, b)`: `y = inA n k = inA t 0 ⟹ n = t ∧ k = 0`.
  --      - First disjunct says `¬ domY 3 (inA t 0)`, FALSE because `inA t 0 = inD 0 t` HAS `domY 3`!!
  --      - Second disjunct says `n ≠ t`, FALSE because `n = t`!!
  --    - In Case `last = (3, b)`: `y = inD x m = inD 0 t ⟹ x = 0`, contradicting `0 < x` or `x < 0`!!
  --    **SO NEITHER CASE CAN EVER EQUAL `v_t`!!**
  -- 2. Is the invariant preserved by EVERY valid non-backtracking step `l` (`inL l.1`, `l ≠ invL prev`)?!
  --    - From `last = (0, b)`:
  --      - Next `l = (0, b)` (same direction, since `l ≠ (0, !b)`!):
  --        - First disjunct: `k` moves further (`k+1` if `b`, `k-1` if `!b`), range shrinks, STILL holds!
  --        - Second disjunct (`b = false, 0 ≤ k, n ≠ t`): `k` becomes `k - 1`:
  --          - If `k = 0`: `k - 1 = -1 < 0`, and for ALL `k' ≤ -1`, `inA n k'` is `planeA`, so `¬ domY 3`! Moves to FIRST disjunct!!
  --          - If `k > 0`: `0 ≤ k - 1 < k`, second disjunct STILL holds!!
  --      - Next `l = (3, b')` (switch to `d`, so `domY 3 (inA n k)` MUST hold!!):
  --        - First disjunct: `k` itself satisfies `domY 3 (inA n k)`, CONTRADICTION!!
  --        - Second disjunct: `0 ≤ k` and `∀ 0 < k' ≤ k, ¬ domY 3 (inA n k')`, FORCES **`k = 0`**!!
  --          So `y = inA n 0 = inD 0 n`!! Stepping by `(3, b')` goes to `inD (if b' then 1 else -1) n`, satisfying Case `last = (3, b')`!!
  --    - From `last = (3, b)`:
  --      - Next `l = (3, b)` (same direction!): `x` moves from `> 0` to `x + 1 > 0`, or `< 0` to `x - 1 < 0`! STILL holds!!
  --      - Next `l = (0, b')` (switch to `a`, so `domY 0 (inD x m)` MUST hold!!):
  --        - `inD x m = inA n k` with `x ≠ 0`! By `inA_eq_inD_iff`, `∃ i : Fin (r+1), x = i ∧ k = i ∧ ...`!
  --        - Since `x ≠ 0`, `i = j.succ` (`j : Fin r`), so `k = j + 1 > 0` AND `n = ρ_j.α + ρ_j.p * c`!
  --        - By `hsink`, `n ≠ t`! By `hdisj`, the ONLY `k' > 0` with `domY 3 (inA n k')` is `k' = j + 1`!
  --        - If `b' = true`: steps to `k' = j + 2 > j + 1`, so for ALL `k'' ≥ j + 2`, `¬ domY 3 (inA n k'')` -> FIRST disjunct!!
  --        - If `b' = false`: steps to `k' = j ≥ 0` (`< j + 1`), `n ≠ t`, and for all `0 < k'' ≤ j`, `¬ domY 3 (inA n k'')` -> SECOND disjunct!!
  -- 3. Does the FIRST step from `v_t` enter the invariant?!
  --    - First step `(0, b)`: goes to `inA t (if b then 1 else -1)`. By `hsink`, for ALL `k' ≠ 0`, `¬ domY 3 (inA t k')` -> FIRST disjunct!!
  --    - First step `(3, b)`: goes to `inD (if b then 1 else -1) t` -> Case `last = (3, b)`!!
  --
  -- **WHOA!! THAT ENTIRE PROOF IS 100% ELEMENTARY AND COMPLETELY SEALED!!**
  let Inv : RLetter → VY rules → Prop := fun prev y =>
    if prev.1 = 0 then
      ∃ n k : ℤ, y = inA rules n k ∧
        ((∀ k' : ℤ, (if prev.2 then k ≤ k' else k' ≤ k) → ¬ domY rules 3 (inA rules n k')) ∨
         (prev.2 = false ∧ 0 ≤ k ∧ n ≠ t ∧
           ∀ k' : ℤ, 0 < k' → k' ≤ k → ¬ domY rules 3 (inA rules n k')))
    else
      ∃ x m : ℤ, y = inD rules x m ∧ (if prev.2 then 0 < x else x < 0)
  have hdom3_inA : ∀ (n k : ℤ), domY rules 3 (inA rules n k) →
      k = 0 ∨ ∃ j : Fin rules.length, k = (j.val + 1 : ℤ) ∧ ∃ c : ℤ, n = rules[j].α + (rules[j].p : ℤ) * c := by
    intro n k hd
    obtain ⟨x, m, heq⟩ := (domY_three_iff rules _).mp hd
    obtain ⟨i, rfl, _, c, hn, _⟩ := (inA_eq_inD_iff rules n k x m).mp heq
    rcases i with ⟨_ | j, hj⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨⟨j, by omega⟩, by simp, c, hn⟩
  have hinv_ne_vt : ∀ prev y, Inv prev y → y ≠ vPt rules t := by
    intro prev y hinv heq
    subst heq
    by_cases hp : prev.1 = 0
    · simp only [Inv, if_pos hp] at hinv
      obtain ⟨n, k, hA, h1 | h2⟩ := hinv
      · obtain ⟨rfl, rfl⟩ := inA_inj hA.symm
        apply h1 0 (by cases prev.2 <;> simp)
        rw [show inA rules n 0 = inD rules 0 n from vPt_eq_inD rules n]
        exact (domY_three_iff rules _).mpr ⟨0, n, rfl⟩
      · obtain ⟨rfl, rfl⟩ := inA_inj hA
        exact h2.2.2.1 rfl
    · simp only [Inv, if_neg hp] at hinv
      obtain ⟨x, m, hD, hx⟩ := hinv
      rw [vPt_eq_inD] at hD
      obtain ⟨rfl, _⟩ := inD_inj hD.symm
      cases hpb : prev.2 <;> simp [hpb] at hx
  have hstep : ∀ (prev l : RLetter) (y : VY rules),
      inL prev.1 → inL l.1 → l ≠ invL prev → Inv prev y → domY rules l.1 y →
      Inv l (stepY rules l y) := by
    intro prev l y hpL hlL hne hinv hdom
    rcases hpL with hp0 | hp3
    · simp only [Inv, if_pos hp0] at hinv
      obtain ⟨n, k, rfl, h1 | h2⟩ := hinv
      · rcases hlL with hl0 | hl3
        · have hb : l.2 = prev.2 := by
            rcases prev with ⟨pv, pb⟩; rcases l with ⟨lv, lb⟩
            simp only at hp0 hl0; subst hp0 hl0
            cases pb <;> cases lb <;> simp [invL] at hne ⊢
          simp only [Inv, if_pos hl0]
          have hsy : stepY rules l (inA rules n k) = inA rules n (k + if l.2 then 1 else -1) := by
            rcases l with ⟨lv, lb⟩; simp only at hl0; subst hl0; exact stepY_a_inA rules lb n k
          refine ⟨n, k + if l.2 then 1 else -1, hsy, Or.inl ?_⟩
          intro k' hk'
          rw [hb] at hk'
          apply h1 k'
          cases hpb : prev.2 <;> simp [hpb] at hk' ⊢ <;> omega
        · exfalso
          exact h1 k (by cases prev.2 <;> simp) (hl3 ▸ hdom)
      · obtain ⟨hpb, hk0, hnt, hno⟩ := h2
        rcases hlL with hl0 | hl3
        · have hlb : l.2 = false := by
            rcases prev with ⟨pv, pb⟩; rcases l with ⟨lv, lb⟩
            simp only at hp0 hl0 hpb; subst hp0 hl0 hpb
            cases lb <;> simp [invL] at hne ⊢
          simp only [Inv, if_pos hl0]
          have hsy : stepY rules l (inA rules n k) = inA rules n (k - 1) := by
            rcases l with ⟨lv, lb⟩; simp only at hl0 hlb; subst hl0 hlb
            simpa [sub_eq_add_neg] using stepY_a_inA rules false n k
          refine ⟨n, k - 1, hsy, ?_⟩
          by_cases hkpos : 0 < k
          · right
            refine ⟨hlb, by omega, hnt, fun k' hk'0 hk'le => hno k' hk'0 (by omega)⟩
          · left
            intro k' hk'
            rw [hlb] at hk'
            simp only [Bool.false_eq_true, ↓reduceIte] at hk'
            intro hd3
            rcases hdom3_inA n k' hd3 with rfl | ⟨j, hj, _⟩ <;> omega
        · -- Switch to `d`! Since `domY 3 (inA n k)` holds, `k = 0`!
          have hkzero : k = 0 := by
            by_contra hknz
            exact hno k (by omega) (le_refl k) (hl3 ▸ hdom)
          subst hkzero
          have hsy : stepY rules l (inA rules n 0) = inD rules (if l.2 then 1 else -1) n := by
            rw [show inA rules n 0 = inD rules 0 n from vPt_eq_inD rules n]
            rcases l with ⟨lv, lb⟩; simp only at hl3; subst hl3
            simpa using stepY_d_inD rules lb 0 n
          simp only [Inv, show l.1 ≠ 0 by rw [hl3]; decide, ↓reduceIte]
          refine ⟨if l.2 then 1 else -1, n, hsy, ?_⟩
          cases l.2 <;> simp
    · simp only [Inv, show prev.1 ≠ 0 by rw [hp3]; decide, ↓reduceIte] at hinv
      obtain ⟨x, m, rfl, hx⟩ := hinv
      rcases hlL with hl0 | hl3
      · -- Switch from `d` (`x ≠ 0`) to `a`!
        obtain ⟨n, k, heq⟩ := (domY_zero_iff rules _).mp (hl0 ▸ hdom)
        obtain ⟨i, rfl, rfl, c, hn, _⟩ := (inA_eq_inD_iff rules n k x m).mp heq.symm
        rcases i with ⟨_ | j, hj⟩
        · cases prev.2 <;> simp at hx
        · let jf : Fin rules.length := ⟨j, by omega⟩
          have hn_jf : n = rules[jf].α + (rules[jf].p : ℤ) * c := hn
          have hnt : n ≠ t := fun heqt => hsink jf c (heqt ▸ hn_jf)
          have hno_other : ∀ k' : ℤ, 0 < k' → k' ≠ (j + 1 : ℤ) → ¬ domY rules 3 (inA rules n k') := by
            intro k' hk'0 hk'ne hd3
            rcases hdom3_inA n k' hd3 with rfl | ⟨j', hj', c', hn'⟩
            · omega
            · have hjeq : jf = j' := hdisj jf j' c c' (hn_jf.symm.trans hn')
              have : j = j'.val := congrArg Fin.val hjeq
              omega
          have hsy : stepY rules l (inD rules ((j + 1 : ℕ) : ℤ) m) =
              inA rules n (((j + 1 : ℕ) : ℤ) + if l.2 then 1 else -1) := by
            rw [heq]
            rcases l with ⟨lv, lb⟩; simp only at hl0; subst hl0; exact stepY_a_inA rules lb n _
          simp only [Inv, if_pos hl0]
          refine ⟨n, ((j + 1 : ℕ) : ℤ) + if l.2 then 1 else -1, hsy, ?_⟩
          cases hlb : l.2
          · right
            refine ⟨rfl, by simp only [Bool.false_eq_true, ↓reduceIte]; omega, hnt, fun k' hk'0 hk'le => ?_⟩
            simp only [Bool.false_eq_true, ↓reduceIte] at hk'le
            exact hno_other k' hk'0 (by omega)
          · left
            intro k' hk'
            simp only [↓reduceIte] at hk'
            exact hno_other k' (by omega) (by omega)
      · have hb : l.2 = prev.2 := by
          rcases prev with ⟨pv, pb⟩; rcases l with ⟨lv, lb⟩
          simp only at hp3 hl3; subst hp3 hl3
          cases pb <;> cases lb <;> simp [invL] at hne ⊢
        have hsy : stepY rules l (inD rules x m) = inD rules (x + if l.2 then 1 else -1) m := by
          rcases l with ⟨lv, lb⟩; simp only at hl3; subst hl3; exact stepY_d_inD rules lb x m
        simp only [Inv, show l.1 ≠ 0 by rw [hl3]; decide, ↓reduceIte]
        refine ⟨x + if l.2 then 1 else -1, m, hsy, ?_⟩
        rw [hb]
        cases hpb : prev.2 <;> simp [hpb] at hx ⊢ <;> omega
  -- Main induction along `w = l :: rest`!
  have hrun : ∀ (rest : List RLetter) (prev : RLetter) (y : VY rules),
      inL prev.1 → ADWord (prev :: rest) → Inv prev y → ¬ ValidADPath rules rest y (vPt rules t) := by
    intro rest
    induction rest with
    | nil =>
      intro prev y _ _ hinv hp
      exact hinv_ne_vt prev y hinv hp
    | cons l tl ih =>
      intro prev y hpL had hinv ⟨hdom, htl⟩
      have hlL : inL l.1 := had.1 l (List.mem_cons_of_mem prev List.mem_cons_self)
      have hne : l ≠ invL prev := (List.isChain_cons_cons.mp had.2).1
      have hinv' := hstep prev l y hpL hlL hne hinv hdom
      have had' : ADWord (l :: tl) :=
        ⟨fun m hm => had.1 m (List.mem_cons_of_mem prev hm), List.IsChain.tail had.2⟩
      exact ih l (stepY rules l y) hlL had' hinv' htl
  intro w had hne hp
  cases w with
  | nil => exact hne rfl
  | cons l rest =>
    obtain ⟨hdom, hrest⟩ := hp
    have hlL : inL l.1 := had.1 l List.mem_cons_self
    have hinv0 : Inv l (stepY rules l (vPt rules t)) := by
      rcases hlL with hl0 | hl3
      · simp only [Inv, if_pos hl0]
        have hsy : stepY rules l (vPt rules t) = inA rules t (if l.2 then 1 else -1) := by
          rcases l with ⟨lv, lb⟩; simp only at hl0; subst hl0
          simpa [vPt] using stepY_a_inA rules lb t 0
        refine ⟨t, if l.2 then 1 else -1, hsy, Or.inl ?_⟩
        intro k' hk' hd3
        rcases hdom3_inA t k' hd3 with rfl | ⟨j, _, c, ht⟩
        · cases hlb : l.2 <;> simp [hlb] at hk'
        · exact hsink j c ht
      · simp only [Inv, show l.1 ≠ 0 by rw [hl3]; decide, ↓reduceIte]
        have hsy : stepY rules l (vPt rules t) = inD rules (if l.2 then 1 else -1) t := by
          rw [vPt_eq_inD]
          rcases l with ⟨lv, lb⟩; simp only at hl3; subst hl3
          simpa using stepY_d_inD rules lb 0 t
        refine ⟨if l.2 then 1 else -1, t, hsy, ?_⟩
        cases l.2 <;> simp
    exact hrun rest l (stepY rules l (vPt rules t)) hlL had hinv0 hrest

/-- Conjugated subgroup `U_t = b^{-t} U b^t`. -/
def UtGen (rules : List ProgRule) (t : ℤ) (idx : FGen rules.length) : Matrix.GeneralLinearGroup Idx ℤ :=
  genGL 1 ^ (-t) * uGen rules idx * genGL 1 ^ t

def UtGrp (rules : List ProgRule) (t : ℤ) : Subgroup (Matrix.GeneralLinearGroup Idx ℤ) :=
  Subgroup.closure (Set.range (UtGen rules t))

lemma mem_UtGrp_iff (rules : List ProgRule) (t : ℤ) (g : Matrix.GeneralLinearGroup Idx ℤ) :
    g ∈ UtGrp rules t ↔ genGL 1 ^ t * g * genGL 1 ^ (-t) ∈ Ugrp rules := by
  let φ : Matrix.GeneralLinearGroup Idx ℤ ≃* Matrix.GeneralLinearGroup Idx ℤ :=
    MulAut.conj (genGL 1 ^ (-t))
  have hU : UtGrp rules t = (Ugrp rules).map φ.toMonoidHom := by
    rw [UtGrp, Ugrp, MonoidHom.map_closure, ← Set.range_comp]
    congr 1; ext x
    simp only [Set.mem_range, Function.comp_apply, MulEquiv.coe_toMonoidHom, φ,
      MulAut.conj_apply, UtGen, zpow_neg, inv_inv]
  rw [hU]
  constructor
  · rintro ⟨u, hu, rfl⟩
    have heq : genGL 1 ^ t * φ.toMonoidHom u * genGL 1 ^ (-t) = u := by
      simp only [MulEquiv.coe_toMonoidHom, φ, MulAut.conj_apply, zpow_neg, inv_inv, mul_assoc,
        mul_inv_cancel, mul_one, mul_inv_cancel_left]
    rw [heq]; exact hu
  · intro h
    refine ⟨genGL 1 ^ t * g * genGL 1 ^ (-t), h, ?_⟩
    simp only [MulEquiv.coe_toMonoidHom, φ, MulAut.conj_apply, zpow_neg, inv_inv, mul_assoc,
      inv_mul_cancel, mul_one, inv_mul_cancel_left]

lemma Ut_le_P (rules : List ProgRule) (t : ℤ) : UtGrp rules t ≤ Pgrp := by
  intro g hg
  have hu := (mem_UtGrp_iff rules t g).mp hg
  have h1 := U_le_P rules hu
  have hb := zpow_mem (genGL_mem_P (v := 1) (by decide)) t
  have : g = (genGL 1 ^ t)⁻¹ * (genGL 1 ^ t * g * genGL 1 ^ (-t)) * genGL 1 ^ t := by
    simp [zpow_neg, mul_assoc]
  rw [this]
  exact mul_mem (mul_mem (inv_mem hb) h1) hb

/-- Theorem (C): `U_t ∩ L = {1}`! -/
theorem Ut_inter_L_eq_one (rules : List ProgRule) (t : ℤ)
    (hdisj : DisjointSources rules) (hsink : NotInSources rules t)
    {ℓ : Matrix.GeneralLinearGroup Idx ℤ} (hU : ℓ ∈ UtGrp rules t) (hL : ℓ ∈ Lgrp) :
    ℓ = 1 := by
  have hu : genGL 1 ^ t * ℓ * genGL 1 ^ (-t) ∈ Ugrp rules := (mem_UtGrp_iff rules t ℓ).mp hU
  obtain ⟨f, hfu⟩ := actP_U_fixes_v0 rules hu
  obtain ⟨w, hw, rfl⟩ := exists_adWord hL
  by_cases hnil : w = []
  · subst hnil; rfl
  · exfalso
    -- Apply `(b^t * ℓ * b^{-t}) * b^t = b^t * ℓ` to `(1, v_0, 1)`!
    have hmul_eq : (genGL 1 ^ t * evalRAAG w * genGL 1 ^ (-t)) * genGL 1 ^ t = genGL 1 ^ t * evalRAAG w := by
      simp [zpow_neg, mul_assoc]
    have hlhs : actP rules ((genGL 1 ^ t * evalRAAG w * genGL 1 ^ (-t)) * genGL 1 ^ t)
        (mul_mem (U_le_P rules hu) (zpow_mem (genGL_mem_P (by decide)) t))
        (mkVHat rules 1 (vPt rules 0)) = mkVHat rules f (vPt rules t) := by
      rw [actP_mul rules (U_le_P rules hu) (zpow_mem (genGL_mem_P (by decide)) t), hfu]
      simpa [vPt] using actP_b_zpow_inA rules t f 0 0
    have hrhs : actP rules (genGL 1 ^ t * evalRAAG w)
        (mul_mem (zpow_mem (genGL_mem_P (by decide)) t) (L_le_P hL))
        (mkVHat rules 1 (vPt rules 0)) =
        actWord rules w (fun l hl => by rcases hw.1 l hl with h | h <;> simp [h])
          (mkVHat rules 1 (vPt rules t)) := by
      rw [actP_mul rules (zpow_mem (genGL_mem_P (by decide)) t) (L_le_P hL)]
      have hbt : actP rules (genGL 1 ^ t) (zpow_mem (genGL_mem_P (by decide)) t)
          (mkVHat rules 1 (vPt rules 0)) = mkVHat rules 1 (vPt rules t) := by
        simpa [vPt] using actP_b_zpow_inA rules t 1 0 0
      rw [hbt, actP_evalRAAG]
    have heq : actWord rules w (fun l hl => by rcases hw.1 l hl with h | h <;> simp [h])
        (mkVHat rules 1 (vPt rules t)) = mkVHat rules f (vPt rules t) := by
      rw [← hrhs, ← hlhs]
      exact actP_congr rules hmul_eq.symm _ _ _
    have hg1 : (actWord rules w (fun l hl => by rcases hw.1 l hl with h | h <;> simp [h])
        (mkVHat rules 1 (vPt rules t))).g = 1 := by rw [heq]; rfl
    have hpath := adWord_stay_in_Y rules w hw 1 (vPt rules t) hg1
    rw [heq] at hpath
    exact no_closed_adPath_at_sink rules t hdisj hsink w hw hnil hpath

/-! ### Theorem (D): `H = ⟨U_t, e⟩` is f.g. free of rank `2r + 2` and transfers membership! -/

abbrev HGen (r : ℕ) := Option (FGen r)

def hGen (rules : List ProgRule) (t : ℤ) : HGen rules.length → Matrix.GeneralLinearGroup Idx ℤ
  | none => genGL 4
  | some idx => UtGen rules t idx

def Hgrp (rules : List ProgRule) (t : ℤ) : Subgroup (Matrix.GeneralLinearGroup Idx ℤ) :=
  Subgroup.closure (Set.range (hGen rules t))

/-- Split a `FreeGroup (HGen r)` word at every `(none, b)` into blocks of `FGen r` letters. -/
def splitHWord {r : ℕ} : List (HGen r × Bool) →
    List (FGen r × Bool) × List (Bool × List (FGen r × Bool))
  | [] => ([], [])
  | (none, b) :: rest =>
    let (u0, bs) := splitHWord rest
    ([], (b, u0) :: bs)
  | (some idx, b) :: rest =>
    let (u0, bs) := splitHWord rest
    ((idx, b) :: u0, bs)

def HBlocksNoPinch {r : ℕ} : List (Bool × List (FGen r × Bool)) → Prop
  | [] => True
  | [_] => True
  | (b₁, u₁) :: (b₂, u₂) :: rest => (b₁ = !b₂ → u₁ ≠ []) ∧ HBlocksNoPinch ((b₂, u₂) :: rest)

lemma splitHWord_props (rules : List ProgRule) (t : ℤ) :
    ∀ L : List (HGen rules.length × Bool), FreeGroup.IsReduced L →
      let (u0, bs) := splitHWord L
      FreeGroup.IsReduced u0 ∧
      (∀ s ∈ bs, FreeGroup.IsReduced s.2) ∧
      HBlocksNoPinch bs ∧
      (bs = [] → u0 = [] → L = []) ∧
      FreeGroup.lift (hGen rules t) (FreeGroup.mk L) =
        FreeGroup.lift (UtGen rules t) (FreeGroup.mk u0) *
          (bs.map fun (b, u) => evalLetter (4, b) * FreeGroup.lift (UtGen rules t) (FreeGroup.mk u)).prod := by
  intro L
  induction L with
  | nil =>
    intro _
    refine ⟨FreeGroup.IsReduced.nil, by simp, trivial, fun _ _ => rfl, by simp⟩
  | cons x rest ih =>
    intro hred
    have hrest : FreeGroup.IsReduced rest := List.IsChain.tail hred
    rcases hs : splitHWord rest with ⟨u0, bs⟩
    have ih' := ih hrest
    rw [hs] at ih'
    obtain ⟨hu0, hbs_red, hbs_np, hnil, heval⟩ := ih'
    rcases x with ⟨_ | idx, b⟩
    · simp only [splitHWord, hs]
      refine ⟨FreeGroup.IsReduced.nil, ?_, ?_, (fun h _ => (List.cons_ne_nil _ _ h).elim), ?_⟩
      · intro s hs'
        rcases List.mem_cons.mp hs' with rfl | hmem
        · exact hu0
        · exact hbs_red s hmem
      · cases bs with
        | nil => trivial
        | cons s2 r2 =>
          rcases s2 with ⟨b2, u2⟩
          refine ⟨fun hb hu0nil => ?_, hbs_np⟩
          -- If `u0 = []` and `bs = (b2, u2) :: r2`, then `rest` MUST start with `(none, b2)`!
          cases rest with
          | nil => simp [splitHWord] at hs
          | cons y ys =>
            rcases y with ⟨_ | iy, by_⟩
            · simp only [splitHWord] at hs
              rcases hs_eq : splitHWord ys with ⟨u', bs'⟩
              rw [hs_eq] at hs
              have hb2 : by_ = b2 := by cases hs; rfl
              rw [FreeGroup.IsReduced, List.isChain_cons_cons] at hred
              have heqb : b = by_ := hred.1 rfl
              subst hb2 heqb; cases b <;> simp at hb
            · simp only [splitHWord] at hs
              rcases hs_eq : splitHWord ys with ⟨u', bs'⟩
              rw [hs_eq] at hs
              cases hs; cases hu0nil
      · have hmk : FreeGroup.mk (((none : HGen rules.length), b) :: rest) =
            (if b then FreeGroup.of none else (FreeGroup.of none)⁻¹) * FreeGroup.mk rest := by
          cases b
          · rw [if_neg Bool.false_ne_true, FreeGroup.of, FreeGroup.inv_mk, FreeGroup.mul_mk]; rfl
          · rw [if_pos rfl, FreeGroup.of, FreeGroup.mul_mk]; rfl
        rw [hmk, map_mul, heval]
        cases b <;> simp [hGen, evalLetter, mul_assoc]
    · simp only [splitHWord, hs]
      have hu0' : FreeGroup.IsReduced ((idx, b) :: u0) := by
        cases hu0_eq : u0 with
        | nil => exact FreeGroup.IsReduced.singleton
        | cons y0 ys0 =>
          -- `rest` must start with `(some y0.1, y0.2)`!
          cases rest with
          | nil => simp [splitHWord] at hs; rcases hs with ⟨rfl, rfl⟩; cases hu0_eq
          | cons y ys =>
            rcases y with ⟨_ | iy, by_⟩
            · simp only [splitHWord] at hs
              rcases splitHWord ys with ⟨u', bs'⟩
              cases hs; cases hu0_eq
            · simp only [splitHWord] at hs
              rcases hs_eq : splitHWord ys with ⟨u', bs'⟩
              rw [hs_eq] at hs
              have hy : (iy, by_) = y0 := by cases hs; cases hu0_eq; rfl
              rw [FreeGroup.IsReduced, List.isChain_cons_cons] at hred
              rw [FreeGroup.IsReduced, List.isChain_cons_cons]
              refine ⟨fun hid => ?_, hu0_eq ▸ hu0⟩
              have h1 : (some idx : HGen rules.length) = some iy := by
                cases hy; exact congrArg some hid
              have h2 := hred.1 h1
              cases hy; exact h2
      refine ⟨hu0', hbs_red, hbs_np, (fun _ h => (List.cons_ne_nil _ _ h).elim), ?_⟩
      have hmk1 : FreeGroup.mk (((some idx : HGen rules.length), b) :: rest) =
          (if b then FreeGroup.of (some idx) else (FreeGroup.of (some idx))⁻¹) * FreeGroup.mk rest := by
        cases b
        · rw [if_neg Bool.false_ne_true, FreeGroup.of, FreeGroup.inv_mk, FreeGroup.mul_mk]; rfl
        · rw [if_pos rfl, FreeGroup.of, FreeGroup.mul_mk]; rfl
      have hmk2 : FreeGroup.mk ((idx, b) :: u0) =
          (if b then FreeGroup.of idx else (FreeGroup.of idx)⁻¹) * FreeGroup.mk u0 := by
        cases b
        · rw [if_neg Bool.false_ne_true, FreeGroup.of, FreeGroup.inv_mk, FreeGroup.mul_mk]; rfl
        · rw [if_pos rfl, FreeGroup.of, FreeGroup.mul_mk]; rfl
      rw [hmk1, hmk2, map_mul, map_mul, heval, mul_assoc]
      cases b <;> simp [hGen]

lemma utGen_free_injective (rules : List ProgRule) (t : ℤ) :
    Function.Injective (FreeGroup.lift (UtGen rules t)) := by
  let φ : Matrix.GeneralLinearGroup Idx ℤ ≃* Matrix.GeneralLinearGroup Idx ℤ :=
    MulAut.conj (genGL 1 ^ (-t))
  have hcomp : FreeGroup.lift (UtGen rules t) = φ.toMonoidHom.comp (FreeGroup.lift (uGen rules)) := by
    apply FreeGroup.ext_hom; intro x
    rw [MonoidHom.comp_apply,
      show FreeGroup.lift (UtGen rules t) (FreeGroup.of x) = UtGen rules t x by simp,
      show FreeGroup.lift (uGen rules) (FreeGroup.of x) = uGen rules x by simp]
    simp only [MulEquiv.coe_toMonoidHom, φ, MulAut.conj_apply, UtGen, zpow_neg, inv_inv]
  rw [hcomp]
  exact φ.injective.comp (uGen_free_injective rules)

/-- Convert any `List (Bool × List (FGen r × Bool))` to a RAAG word with explicit `eBlocks`. -/
lemma build_hnn_raag_word (rules : List ProgRule) (t : ℤ)
    (hdisj : DisjointSources rules) (hsink : NotInSources rules t)
    (u0 : List (FGen rules.length × Bool))
    (bs : List (Bool × List (FGen rules.length × Bool)))
    (hbs_red : ∀ s ∈ bs, FreeGroup.IsReduced s.2)
    (hbs_np : HBlocksNoPinch bs) :
    ∃ (p0 : List RLetter) (segs : List (Bool × List RLetter)),
      (∀ l ∈ p0, l.1 ≠ 4) ∧
      (∀ s ∈ segs, ∀ l ∈ s.2, l.1 ≠ 4) ∧
      evalRAAG p0 = FreeGroup.lift (UtGen rules t) (FreeGroup.mk u0) ∧
      segs.map Prod.fst = bs.map Prod.fst ∧
      SegsNoPinch segs ∧
      evalRAAG (p0 ++ (segs.map fun (b, ws) => (4, b) :: ws).flatten) =
        FreeGroup.lift (UtGen rules t) (FreeGroup.mk u0) *
          (bs.map fun (b, u) => evalLetter (4, b) * FreeGroup.lift (UtGen rules t) (FreeGroup.mk u)).prod ∧
      eBlocks (p0 ++ (segs.map fun (b, ws) => (4, b) :: ws).flatten) = (p0, segs) := by
  have hUt_P : ∀ u : List (FGen rules.length × Bool),
      ∃ w : List RLetter, (∀ l ∈ w, l.1 ≠ 4) ∧
        evalRAAG w = FreeGroup.lift (UtGen rules t) (FreeGroup.mk u) := by
    intro u
    have hmem : FreeGroup.lift (UtGen rules t) (FreeGroup.mk u) ∈ Pgrp := by
      apply Ut_le_P rules t
      have : FreeGroup.lift (UtGen rules t) (FreeGroup.mk u) ∈ (FreeGroup.lift (UtGen rules t)).range :=
        ⟨FreeGroup.mk u, rfl⟩
      rw [MonoidHom.range_eq_map, ← FreeGroup.closure_range_of, MonoidHom.map_closure,
        ← Set.range_comp] at this
      have hc : (FreeGroup.lift (UtGen rules t) ∘ FreeGroup.of) = UtGen rules t := by
        funext x; simp
      rw [hc] at this; exact this
    exact mem_subG_iff_exists_word.mp hmem
  have hUt_mem : ∀ u : List (FGen rules.length × Bool),
      FreeGroup.lift (UtGen rules t) (FreeGroup.mk u) ∈ UtGrp rules t := by
    intro u
    have : FreeGroup.lift (UtGen rules t) (FreeGroup.mk u) ∈ (FreeGroup.lift (UtGen rules t)).range :=
      ⟨FreeGroup.mk u, rfl⟩
    rw [MonoidHom.range_eq_map, ← FreeGroup.closure_range_of, MonoidHom.map_closure,
      ← Set.range_comp] at this
    have hc : (FreeGroup.lift (UtGen rules t) ∘ FreeGroup.of) = UtGen rules t := by
      funext x; simp
    rw [hc] at this; exact this
  obtain ⟨p0, hp0_ne4, hp0_ev⟩ := hUt_P u0
  -- Build `segs` by induction on `bs`
  have hsegs_build : ∀ (bs : List (Bool × List (FGen rules.length × Bool))),
      (∀ s ∈ bs, FreeGroup.IsReduced s.2) → HBlocksNoPinch bs →
      ∃ segs : List (Bool × List RLetter),
        (∀ s ∈ segs, ∀ l ∈ s.2, l.1 ≠ 4) ∧
        segs.map Prod.fst = bs.map Prod.fst ∧
        SegsNoPinch segs ∧
        evalRAAG (segs.map fun (b, ws) => (4, b) :: ws).flatten =
          (bs.map fun (b, u) => evalLetter (4, b) * FreeGroup.lift (UtGen rules t) (FreeGroup.mk u)).prod ∧
        eBlocks (segs.map fun (b, ws) => (4, b) :: ws).flatten = ([], segs) := by
    intro bs
    induction bs with
    | nil =>
      intro _ _
      exact ⟨[], by simp, rfl, trivial, by simp [evalRAAG], rfl⟩
    | cons s rest ih =>
      rcases s with ⟨b, u⟩
      intro hred hnp
      have hrest_red : ∀ s' ∈ rest, FreeGroup.IsReduced s'.2 :=
        fun s' hs' => hred s' (List.mem_cons_of_mem _ hs')
      have hrest_np : HBlocksNoPinch rest := by
        cases rest with
        | nil => trivial
        | cons _ _ => exact hnp.2
      obtain ⟨rsegs, hr_ne4, hr_map, hr_np, hr_ev, hr_eb⟩ := ih hrest_red hrest_np
      obtain ⟨pu, hpu_ne4, hpu_ev⟩ := hUt_P u
      refine ⟨(b, pu) :: rsegs, ?_, by simp [hr_map], ?_, ?_, ?_⟩
      · intro s' hs'
        rcases List.mem_cons.mp hs' with rfl | hmem
        · exact hpu_ne4
        · exact hr_ne4 s' hmem
      · cases rsegs with
        | nil => trivial
        | cons s2 r2 =>
          rcases s2 with ⟨b2, w2⟩
          cases rest with
          | nil => simp at hr_map
          | cons t2 rt2 =>
            rcases t2 with ⟨bt2, ut2⟩
            simp only [List.map_cons, List.cons.injEq] at hr_map
            obtain ⟨rfl, _⟩ := hr_map
            refine ⟨fun hb hL => ?_, hr_np⟩
            have hune : u ≠ [] := hnp.1 hb
            have hu_red : FreeGroup.IsReduced u := hred (b, u) List.mem_cons_self
            have hmk_ne1 : FreeGroup.mk u ≠ 1 := by
              intro h1
              have htw := congrArg FreeGroup.toWord h1
              rw [FreeGroup.toWord_mk, hu_red.reduce_eq, FreeGroup.toWord_one] at htw
              exact hune htw
            have hval_ne1 : FreeGroup.lift (UtGen rules t) (FreeGroup.mk u) ≠ 1 := by
              intro h1
              exact hmk_ne1 (utGen_free_injective rules t (h1.trans (map_one _).symm))
            exact hval_ne1 (Ut_inter_L_eq_one rules t hdisj hsink (hUt_mem u) (hpu_ev ▸ hL))
      · simp only [List.map_cons, List.flatten_cons, List.cons_append, evalRAAG, evalRAAG_append,
          hpu_ev, hr_ev, List.prod_cons, mul_assoc]
      · simp only [List.map_cons, List.flatten_cons, List.cons_append]
        rw [eBlocks, eBlocks_append_noE hpu_ne4, hr_eb]
        simp
  obtain ⟨segs, hs_ne4, hs_map, hs_np, hs_ev, hs_eb⟩ := hsegs_build bs hbs_red hbs_np
  refine ⟨p0, segs, hp0_ne4, hs_ne4, hp0_ev, hs_map, hs_np, ?_, ?_⟩
  · rw [evalRAAG_append, hp0_ev, hs_ev]
  · rw [eBlocks_append_noE hp0_ne4, hs_eb]; simp

/-- Theorem (D1): `FreeGroup.lift (hGen rules t)` is INJECTIVE, so `H = ⟨U_t, e⟩` is free of rank `2r + 2`! -/
theorem hGen_free_injective (rules : List ProgRule) (t : ℤ)
    (hdisj : DisjointSources rules) (hsink : NotInSources rules t) :
    Function.Injective (FreeGroup.lift (hGen rules t)) := by
  rw [injective_iff_map_eq_one]
  intro w hw1
  let L := w.toWord
  have hred : FreeGroup.IsReduced L := FreeGroup.isReduced_toWord
  rcases hs : splitHWord L with ⟨u0, bs⟩
  have hsp := splitHWord_props rules t L hred
  rw [hs] at hsp
  obtain ⟨hu0_red, hbs_red, hbs_np, hnil, heval⟩ := hsp
  rw [FreeGroup.mk_toWord, hw1] at heval
  cases bs with
  | nil =>
    simp only [List.map_nil, List.prod_nil, mul_one] at heval
    have hu0_mk1 : FreeGroup.mk u0 = 1 :=
      utGen_free_injective rules t (heval.symm.trans (map_one _).symm)
    have hu0_nil : u0 = [] := by
      have htw := congrArg FreeGroup.toWord hu0_mk1
      rw [FreeGroup.toWord_mk, hu0_red.reduce_eq, FreeGroup.toWord_one] at htw
      exact htw
    have hLnil : L = [] := hnil rfl hu0_nil
    exact FreeGroup.toWord_eq_nil_iff.mp hLnil
  | cons s rest =>
    exfalso
    obtain ⟨p0, segs, _, _, _, hs_map, hs_np, hs_ev, hs_eb⟩ :=
      build_hnn_raag_word rules t hdisj hsink u0 (s :: rest) hbs_red hbs_np
    have hne : segs ≠ [] := by
      intro h; rw [h] at hs_map; simp at hs_map
    have hW1 : evalRAAG (p0 ++ (segs.map fun (b, ws) => (4, b) :: ws).flatten) = 1 :=
      hs_ev.trans heval.symm
    exact britton_eBlocks _ _ rfl (by rw [hs_eb]; exact hne) (by rw [hs_eb]; exact hs_np) hW1

/-- `Hgrp rules t` is finitely generated and free! -/
theorem Hgrp_fg_and_free (rules : List ProgRule) (t : ℤ)
    (hdisj : DisjointSources rules) (hsink : NotInSources rules t) :
    (Hgrp rules t).FG ∧ IsFreeGroup (Hgrp rules t) := by
  have hfg : (Hgrp rules t).FG := by
    classical
    refine ⟨Finset.univ.image (hGen rules t), ?_⟩
    simp [Hgrp, Finset.coe_image, Finset.coe_univ]
  have hfree : IsFreeGroup (Hgrp rules t) := by
    let φ : FreeGroup (HGen rules.length) →* Hgrp rules t :=
      (FreeGroup.lift (hGen rules t)).codRestrict (Hgrp rules t) fun w => by
        induction w using FreeGroup.induction_on with
        | C1 => exact one_mem _
        | of x =>
          rw [show FreeGroup.lift (hGen rules t) (FreeGroup.of x) = hGen rules t x by simp]
          exact Subgroup.subset_closure ⟨x, rfl⟩
        | inv_of x =>
          rw [map_inv, show FreeGroup.lift (hGen rules t) (FreeGroup.of x) = hGen rules t x by simp]
          exact inv_mem (Subgroup.subset_closure ⟨x, rfl⟩)
        | mul x y ihx ihy => rw [map_mul]; exact mul_mem ihx ihy
    have hinj : Function.Injective φ := fun a b hab =>
      hGen_free_injective rules t hdisj hsink (congrArg Subtype.val hab)
    have hsurj : Function.Surjective φ := by
      rintro ⟨x, hx⟩
      have hx' : x ∈ (FreeGroup.lift (hGen rules t)).range := by
        rw [MonoidHom.range_eq_map, ← FreeGroup.closure_range_of, MonoidHom.map_closure,
          ← Set.range_comp]
        have hc : (FreeGroup.lift (hGen rules t) ∘ FreeGroup.of) = hGen rules t := by
          funext a; simp
        rw [hc]; exact hx
      obtain ⟨w, hw⟩ := hx'
      exact ⟨w, Subtype.ext hw⟩
    exact IsFreeGroup.ofMulEquiv (MulEquiv.ofBijective φ ⟨hinj, hsurj⟩)
  exact ⟨hfg, hfree⟩

/-- Theorem (D2): Transfer to centralizer extension (`g e g⁻¹ ∈ H ↔ g ∈ U_t L` for `g ∈ P`)! -/
theorem transfer_mem_H (rules : List ProgRule) (t : ℤ)
    (hdisj : DisjointSources rules) (hsink : NotInSources rules t)
    {g : Matrix.GeneralLinearGroup Idx ℤ} (hg : g ∈ Pgrp) :
    g * genGL 4 * g⁻¹ ∈ Hgrp rules t ↔
      ∃ u ∈ UtGrp rules t, ∃ ℓ ∈ Lgrp, g = u * ℓ := by
  have he_mem : genGL 4 ∈ Hgrp rules t := Subgroup.subset_closure ⟨none, rfl⟩
  have hUt_le_H : UtGrp rules t ≤ Hgrp rules t := by
    rw [UtGrp, Subgroup.closure_le]
    rintro _ ⟨idx, rfl⟩
    exact Subgroup.subset_closure ⟨some idx, rfl⟩
  constructor
  · intro hmem
    have hrange : (g * genGL 4 * g⁻¹)⁻¹ ∈ (FreeGroup.lift (hGen rules t)).range := by
      rw [MonoidHom.range_eq_map, ← FreeGroup.closure_range_of, MonoidHom.map_closure,
        ← Set.range_comp]
      have hc : (FreeGroup.lift (hGen rules t) ∘ FreeGroup.of) = hGen rules t := by
        funext a; simp
      rw [hc]; exact inv_mem hmem
    obtain ⟨w, hw⟩ := hrange
    let L := w.toWord
    have hred : FreeGroup.IsReduced L := FreeGroup.isReduced_toWord
    rcases hs : splitHWord L with ⟨u0, bs⟩
    have hsp := splitHWord_props rules t L hred
    rw [hs] at hsp
    obtain ⟨_, hbs_red, hbs_np, _, heval⟩ := hsp
    rw [FreeGroup.mk_toWord, hw] at heval
    obtain ⟨p0, segs, hp0_ne4, hs_ne4, hp0_ev, _, hs_np, hs_ev, hs_eb⟩ :=
      build_hnn_raag_word rules t hdisj hsink u0 bs hbs_red hbs_np
    obtain ⟨wg, hwg_ne4, hwg_ev⟩ := mem_subG_iff_exists_word.mp hg
    obtain ⟨wgi, hwgi_ne4, hwgi_ev⟩ := mem_subG_iff_exists_word.mp (inv_mem hg)
    let Wtail := (segs.map fun (b, ws) => (4, b) :: ws).flatten
    let Wall := wg ++ (4, true) :: (wgi ++ p0 ++ Wtail)
    have hWall_eval : evalRAAG Wall = 1 := by
      simp only [Wall, Wtail, evalRAAG_append, evalRAAG, evalLetter, ↓reduceIte, hwg_ev, hwgi_ev,
        List.append_assoc]
      have htail : evalRAAG (p0 ++ Wtail) = (g * genGL 4 * g⁻¹)⁻¹ :=
        hs_ev.trans heval.symm
      rw [← evalRAAG_append, htail]
      simp only [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left,
        mul_inv_cancel]
    have hwgi_p0_ne4 : ∀ l ∈ wgi ++ p0, l.1 ≠ 4 := fun l hl => by
      rcases List.mem_append.mp hl with h | h
      · exact hwgi_ne4 l h
      · exact hp0_ne4 l h
    have hWall_eb : eBlocks Wall = (wg, (true, wgi ++ p0) :: segs) := by
      simp only [Wall, eBlocks_append_noE hwg_ne4, eBlocks, ↓reduceIte]
      have h1 : eBlocks (wgi ++ p0 ++ Wtail) = (wgi ++ p0, segs) := by
        rw [List.append_assoc, eBlocks_append_noE hwgi_ne4, hs_eb]
      rw [h1]; simp
    have hnot_np : ¬ SegsNoPinch ((true, wgi ++ p0) :: segs) := fun hnp =>
      britton_eBlocks Wall.length Wall rfl (by rw [hWall_eb]; simp) (by rw [hWall_eb]; exact hnp) hWall_eval
    cases segs with
    | nil => exact (hnot_np trivial).elim
    | cons s1 r1 =>
      rcases s1 with ⟨b1, w1⟩
      simp only [SegsNoPinch, not_and] at hnot_np
      have hL_in : evalRAAG (wgi ++ p0) ∈ Lgrp := by
        by_contra hnotL
        exact hnot_np (fun _ => hnotL) hs_np
      rw [evalRAAG_append, hwgi_ev, hp0_ev] at hL_in
      have hu_mem : FreeGroup.lift (UtGen rules t) (FreeGroup.mk u0) ∈ UtGrp rules t := by
        have : FreeGroup.lift (UtGen rules t) (FreeGroup.mk u0) ∈ (FreeGroup.lift (UtGen rules t)).range :=
          ⟨FreeGroup.mk u0, rfl⟩
        rw [MonoidHom.range_eq_map, ← FreeGroup.closure_range_of, MonoidHom.map_closure,
          ← Set.range_comp] at this
        have hc : (FreeGroup.lift (UtGen rules t) ∘ FreeGroup.of) = UtGen rules t := by
          funext a; simp
        rw [hc] at this; exact this
      refine ⟨FreeGroup.lift (UtGen rules t) (FreeGroup.mk u0), hu_mem,
        (g⁻¹ * FreeGroup.lift (UtGen rules t) (FreeGroup.mk u0))⁻¹, inv_mem hL_in, ?_⟩
      simp only [mul_inv_rev, inv_inv, mul_inv_cancel_left]
  · rintro ⟨u, hu, ℓ, hℓ, rfl⟩
    have hcomm : genGL 4 * ℓ = ℓ * genGL 4 := by
      obtain ⟨w, hw, rfl⟩ := mem_subG_iff_exists_word.mp hℓ
      have hcomm' := evalLetter_comm_list (l := (4, true)) (w := w) fun m hm => by
        rcases hw m hm with h | h <;> simp [h, adj5]
      simpa [evalLetter] using hcomm'
    have heq : u * ℓ * genGL 4 * (u * ℓ)⁻¹ = u * genGL 4 * u⁻¹ := by
      calc u * ℓ * genGL 4 * (u * ℓ)⁻¹
          = u * (ℓ * genGL 4) * ℓ⁻¹ * u⁻¹ := by simp only [mul_inv_rev, mul_assoc]
        _ = u * (genGL 4 * ℓ) * ℓ⁻¹ * u⁻¹ := by rw [← hcomm]
        _ = u * genGL 4 * u⁻¹ := by simp only [mul_assoc, mul_inv_cancel_left]
    rw [heq]
    exact mul_mem (mul_mem (hUt_le_H hu) he_mem) (inv_mem (hUt_le_H hu))

/-- Master Theorem of Parts 1 & 2: Given progression rules with disjoint sources and sink `t`,
`Hgrp rules t ≤ GL₁₀(ℤ)` is f.g. free and `b^k e b^{-k} ∈ H ↔ RuleEquiv rules (t + k) t`! -/
theorem kazachkov_matrix_realization (rules : List ProgRule) (t : ℤ)
    (hdisj : DisjointSources rules) (hsink : NotInSources rules t) :
    (Hgrp rules t).FG ∧ IsFreeGroup (Hgrp rules t) ∧
    ∀ k : ℤ, genGL 1 ^ k * genGL 4 * genGL 1 ^ (-k) ∈ Hgrp rules t ↔ RuleEquiv rules (t + k) t := by
  obtain ⟨hfg, hfree⟩ := Hgrp_fg_and_free rules t hdisj hsink
  refine ⟨hfg, hfree, fun k => ?_⟩
  have hbk : genGL 1 ^ k ∈ Pgrp := zpow_mem (genGL_mem_P (by decide)) k
  rw [show genGL 1 ^ (-k) = (genGL 1 ^ k)⁻¹ from zpow_neg _ k,
    transfer_mem_H rules t hdisj hsink hbk]
  rw [← double_coset_iff rules (t + k) t]
  constructor
  · rintro ⟨u, hu, ℓ, hℓ, heq⟩
    have hu' : genGL 1 ^ t * u * genGL 1 ^ (-t) ∈ Ugrp rules := (mem_UtGrp_iff rules t u).mp hu
    refine ⟨(genGL 1 ^ t * u * genGL 1 ^ (-t))⁻¹, inv_mem hu', ℓ⁻¹, inv_mem hℓ, ?_⟩
    rw [zpow_add, heq]
    simp only [zpow_neg, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left, mul_inv_cancel, mul_one]
  · rintro ⟨u, hu, ℓ, hℓ, heq⟩
    have hu' : genGL 1 ^ (-t) * u⁻¹ * genGL 1 ^ t ∈ UtGrp rules t := by
      rw [mem_UtGrp_iff]
      simpa [zpow_neg, mul_assoc] using inv_mem hu
    refine ⟨genGL 1 ^ (-t) * u⁻¹ * genGL 1 ^ t, hu', ℓ⁻¹, inv_mem hℓ, ?_⟩
    have h1 : genGL 1 ^ (t + k) = u⁻¹ * genGL 1 ^ t * ℓ⁻¹ := by
      rw [← heq]
      simp only [mul_assoc, inv_mul_cancel_left, mul_inv_cancel, mul_one]
    calc genGL 1 ^ k = genGL 1 ^ (-t) * genGL 1 ^ (t + k) := by rw [← zpow_add]; simp
      _ = genGL 1 ^ (-t) * (u⁻¹ * genGL 1 ^ t * ℓ⁻¹) := by rw [h1]
      _ = (genGL 1 ^ (-t) * u⁻¹ * genGL 1 ^ t) * ℓ⁻¹ := by simp only [mul_assoc]

/-!
## Part 3: Undecidable `PartrecToTM2` Machine → 5-Counter Machine → `List ProgRule`
-/

/-! ### Part 3A: Generic Sink Lemma for Deterministic Progression Systems -/

def FwdStep (rules : List ProgRule) (n m : ℤ) : Prop :=
  ∃ (j : Fin rules.length) (k : ℤ),
    n = rules[j].α + (rules[j].p : ℤ) * k ∧ m = rules[j].β + (rules[j].q : ℤ) * k

lemma fwdStep_deterministic {rules : List ProgRule} (hdisj : DisjointSources rules)
    {n m₁ m₂ : ℤ} (h₁ : FwdStep rules n m₁) (h₂ : FwdStep rules n m₂) : m₁ = m₂ := by
  obtain ⟨j₁, k₁, hn₁, hm₁⟩ := h₁
  obtain ⟨j₂, k₂, hn₂, hm₂⟩ := h₂
  have hjeq : j₁ = j₂ := hdisj j₁ j₂ k₁ k₂ (hn₁.symm.trans hn₂)
  subst hjeq
  have hp : (rules[j₁].p : ℤ) ≠ 0 := ne_of_gt (Int.natCast_pos.mpr rules[j₁].hp)
  have hk : k₁ = k₂ := by
    have hmul : (rules[j₁].p : ℤ) * k₁ = (rules[j₁].p : ℤ) * k₂ := by linarith
    exact mul_left_cancel₀ hp hmul
  rw [hm₁, hm₂, hk]

lemma not_fwdStep_of_notInSources {rules : List ProgRule} {t : ℤ}
    (hsink : NotInSources rules t) {m : ℤ} : ¬ FwdStep rules t m := by
  rintro ⟨j, k, ht, _⟩
  exact hsink j k ht

/-- Sink Lemma: For any `rules` with disjoint sources and sink `t`, symmetric equivalence to `t`
coincides with directed reachability to `t`! -/
theorem ruleEquiv_sink_iff (rules : List ProgRule) (t : ℤ)
    (hdisj : DisjointSources rules) (hsink : NotInSources rules t) (x : ℤ) :
    RuleEquiv rules x t ↔ Relation.ReflTransGen (FwdStep rules) x t := by
  constructor
  · intro h
    suffices ∀ a b, RuleEquiv rules a b →
        Relation.ReflTransGen (FwdStep rules) b t → Relation.ReflTransGen (FwdStep rules) a t from
      this x t h Relation.ReflTransGen.refl
    intro a b hab
    induction hab using Relation.ReflTransGen.head_induction_on with
    | refl => exact id
    | head hstep _ ih =>
      intro hbt
      have hbt' := ih hbt
      rcases hstep with ⟨j, k, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · exact Relation.ReflTransGen.head ⟨j, k, h1, h2⟩ hbt'
      · cases hbt' using Relation.ReflTransGen.head_induction_on with
        | refl => exact (not_fwdStep_of_notInSources hsink ⟨j, k, h1, h2⟩).elim
        | head hstep' hrest =>
          have heq := fwdStep_deterministic hdisj hstep' ⟨j, k, h1, h2⟩
          subst heq
          exact hrest
  · clear hdisj hsink
    intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hs ih =>
      obtain ⟨j, k, h1, h2⟩ := hs
      exact ih.tail ⟨j, k, Or.inl ⟨h1, h2⟩⟩

/-! ### Part 3B: Generic 5-Counter Machine → `List ProgRule` -/

inductive CMInstr (M : ℕ)
  | halt
  | add (r : Fin 5) (k : ℕ) (next : Fin M)
  | decBranch (r : Fin 5) (posNext zeroNext : Fin M)

def cmPrime : Fin 5 → ℕ
  | 0 => 2
  | 1 => 3
  | 2 => 5
  | 3 => 7
  | 4 => 11

lemma cmPrime_pos (r : Fin 5) : 0 < cmPrime r := by
  fin_cases r <;> decide

lemma cmPrime_prime (r : Fin 5) : Nat.Prime (cmPrime r) := by
  fin_cases r <;> decide

abbrev CMCfg (M : ℕ) := Fin M × (Fin 5 → ℕ)

def cmStep {M : ℕ} (prog : Fin M → CMInstr M) (cfg : CMCfg M) : Option (CMCfg M) :=
  match prog cfg.1 with
  | .halt => none
  | .add r k next => some (next, Function.update cfg.2 r (cfg.2 r + k))
  | .decBranch r posNext zeroNext =>
    if 0 < cfg.2 r then some (posNext, Function.update cfg.2 r (cfg.2 r - 1))
    else some (zeroNext, cfg.2)

def encCounters (c : Fin 5 → ℕ) : ℕ :=
  2 ^ c 0 * 3 ^ c 1 * 5 ^ c 2 * 7 ^ c 3 * 11 ^ c 4

def encCM {M : ℕ} (cfg : CMCfg M) : ℕ :=
  cfg.1.val + M * encCounters cfg.2

lemma encCounters_pos (c : Fin 5 → ℕ) : 0 < encCounters c := by
  unfold encCounters; positivity

lemma encCounters_update_add (c : Fin 5 → ℕ) (r : Fin 5) (k : ℕ) :
    encCounters (Function.update c r (c r + k)) = cmPrime r ^ k * encCounters c := by
  fin_cases r <;> simp [encCounters, cmPrime, pow_add] <;> ring

lemma encCounters_update_sub (c : Fin 5 → ℕ) (r : Fin 5) (h : 0 < c r) :
    cmPrime r * encCounters (Function.update c r (c r - 1)) = encCounters c := by
  fin_cases r <;> simp [encCounters, cmPrime]
  · have h1 : c 0 = c 0 - 1 + 1 := (Nat.sub_add_cancel h).symm
    (conv_rhs => rw [h1, pow_succ]); ring
  · have h1 : c 1 = c 1 - 1 + 1 := (Nat.sub_add_cancel h).symm
    (conv_rhs => rw [h1, pow_succ]); ring
  · have h1 : c 2 = c 2 - 1 + 1 := (Nat.sub_add_cancel h).symm
    (conv_rhs => rw [h1, pow_succ]); ring
  · have h1 : c 3 = c 3 - 1 + 1 := (Nat.sub_add_cancel h).symm
    (conv_rhs => rw [h1, pow_succ]); ring
  · have h1 : c 4 = c 4 - 1 + 1 := (Nat.sub_add_cancel h).symm
    (conv_rhs => rw [h1, pow_succ]); ring

lemma cmPrime_dvd_encCounters_iff (c : Fin 5 → ℕ) (r : Fin 5) :
    cmPrime r ∣ encCounters c ↔ 0 < c r := by
  constructor
  · intro hd
    have hndvd : ∀ a b : ℕ, Nat.Prime a → Nat.Prime b → a ≠ b → ∀ k : ℕ, ¬ a ∣ b ^ k := by
      intro a b ha hb hne k h
      exact hne ((Nat.prime_dvd_prime_iff_eq ha hb).mp (ha.dvd_of_dvd_pow h))
    fin_cases r <;> simp only [encCounters, cmPrime] at hd ⊢
    · have hp : Nat.Prime 2 := by decide
      rcases hp.dvd_mul.mp hd with h | h
      · rcases hp.dvd_mul.mp h with h | h
        · rcases hp.dvd_mul.mp h with h | h
          · rcases hp.dvd_mul.mp h with h | h
            · by_contra hc0; have h0 : c 0 = 0 := Nat.eq_zero_of_not_pos (by simpa using hc0)
              rw [h0, pow_zero] at h; omega
            · exact (hndvd 2 3 (by decide) (by decide) (by decide) _ h).elim
          · exact (hndvd 2 5 (by decide) (by decide) (by decide) _ h).elim
        · exact (hndvd 2 7 (by decide) (by decide) (by decide) _ h).elim
      · exact (hndvd 2 11 (by decide) (by decide) (by decide) _ h).elim
    · have hp : Nat.Prime 3 := by decide
      rcases hp.dvd_mul.mp hd with h | h
      · rcases hp.dvd_mul.mp h with h | h
        · rcases hp.dvd_mul.mp h with h | h
          · rcases hp.dvd_mul.mp h with h | h
            · exact (hndvd 3 2 (by decide) (by decide) (by decide) _ h).elim
            · by_contra hc0; have h0 : c 1 = 0 := Nat.eq_zero_of_not_pos (by simpa using hc0)
              rw [h0, pow_zero] at h; omega
          · exact (hndvd 3 5 (by decide) (by decide) (by decide) _ h).elim
        · exact (hndvd 3 7 (by decide) (by decide) (by decide) _ h).elim
      · exact (hndvd 3 11 (by decide) (by decide) (by decide) _ h).elim
    · have hp : Nat.Prime 5 := by decide
      rcases hp.dvd_mul.mp hd with h | h
      · rcases hp.dvd_mul.mp h with h | h
        · rcases hp.dvd_mul.mp h with h | h
          · rcases hp.dvd_mul.mp h with h | h
            · exact (hndvd 5 2 (by decide) (by decide) (by decide) _ h).elim
            · exact (hndvd 5 3 (by decide) (by decide) (by decide) _ h).elim
          · by_contra hc0; have h0 : c 2 = 0 := Nat.eq_zero_of_not_pos (by simpa using hc0)
            rw [h0, pow_zero] at h; omega
        · exact (hndvd 5 7 (by decide) (by decide) (by decide) _ h).elim
      · exact (hndvd 5 11 (by decide) (by decide) (by decide) _ h).elim
    · have hp : Nat.Prime 7 := by decide
      rcases hp.dvd_mul.mp hd with h | h
      · rcases hp.dvd_mul.mp h with h | h
        · rcases hp.dvd_mul.mp h with h | h
          · rcases hp.dvd_mul.mp h with h | h
            · exact (hndvd 7 2 (by decide) (by decide) (by decide) _ h).elim
            · exact (hndvd 7 3 (by decide) (by decide) (by decide) _ h).elim
          · exact (hndvd 7 5 (by decide) (by decide) (by decide) _ h).elim
        · by_contra hc0; have h0 : c 3 = 0 := Nat.eq_zero_of_not_pos (by simpa using hc0)
          rw [h0, pow_zero] at h; omega
      · exact (hndvd 7 11 (by decide) (by decide) (by decide) _ h).elim
    · have hp : Nat.Prime 11 := by decide
      rcases hp.dvd_mul.mp hd with h | h
      · rcases hp.dvd_mul.mp h with h | h
        · rcases hp.dvd_mul.mp h with h | h
          · rcases hp.dvd_mul.mp h with h | h
            · exact (hndvd 11 2 (by decide) (by decide) (by decide) _ h).elim
            · exact (hndvd 11 3 (by decide) (by decide) (by decide) _ h).elim
          · exact (hndvd 11 5 (by decide) (by decide) (by decide) _ h).elim
        · exact (hndvd 11 7 (by decide) (by decide) (by decide) _ h).elim
      · by_contra hc0; have h0 : c 4 = 0 := Nat.eq_zero_of_not_pos (by simpa using hc0)
        rw [h0, pow_zero] at h; omega
  · intro h
    exact ⟨encCounters (Function.update c r (c r - 1)), (encCounters_update_sub c r h).symm⟩

lemma encCounters_injective : Function.Injective encCounters := by
  intro c₁ c₂ h
  funext r
  have hfact := congrArg (fun n => n.factorization (cmPrime r)) h
  have hval : ∀ c : Fin 5 → ℕ, (encCounters c).factorization (cmPrime r) = c r := by
    intro c
    have h2 : Nat.Prime 2 := by decide
    have h3 : Nat.Prime 3 := by decide
    have h5 : Nat.Prime 5 := by decide
    have h7 : Nat.Prime 7 := by decide
    have h11 : Nat.Prime 11 := by decide
    unfold encCounters
    rw [Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_mul (by positivity) (by positivity)]
    simp only [Finsupp.coe_add, Pi.add_apply, Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply,
      smul_eq_mul, h2.factorization, h3.factorization, h5.factorization, h7.factorization,
      h11.factorization, Finsupp.single_apply]
    fin_cases r <;> simp [cmPrime]
  rw [hval c₁, hval c₂] at hfact
  exact hfact

lemma encCM_injective {M : ℕ} (hM : 0 < M) : Function.Injective (encCM (M := M)) := by
  intro ⟨q₁, c₁⟩ ⟨q₂, c₂⟩ h
  simp only [encCM] at h
  have hq : q₁.val = q₂.val := by
    have hm := congrArg (· % M) h
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt q₁.isLt, Nat.mod_eq_of_lt q₂.isLt] at hm
    exact hm
  have hc : encCounters c₁ = encCounters c₂ := by
    have hmul : M * encCounters c₁ = M * encCounters c₂ := by omega
    exact Nat.eq_of_mul_eq_mul_left hM hmul
  exact Prod.ext (Fin.ext hq) (encCounters_injective hc)

def cmRulesAt {M : ℕ} (hM : 0 < M) (prog : Fin M → CMInstr M) (q : Fin M) : List ProgRule :=
  match prog q with
  | .halt => []
  | .add r k next =>
    [{ α := (q.val : ℤ), p := M, β := (next.val : ℤ), q := M * cmPrime r ^ k,
       hp := hM, hq := Nat.mul_pos hM (pow_pos (cmPrime_pos r) k) }]
  | .decBranch r posNext zeroNext =>
    { α := (q.val : ℤ), p := M * cmPrime r, β := (posNext.val : ℤ), q := M,
      hp := Nat.mul_pos hM (cmPrime_pos r), hq := hM } ::
    ((List.finRange (cmPrime r - 1)).map fun a =>
      { α := (q.val : ℤ) + (M : ℤ) * ((a.val + 1 : ℕ) : ℤ),
        p := M * cmPrime r,
        β := (zeroNext.val : ℤ) + (M : ℤ) * ((a.val + 1 : ℕ) : ℤ),
        q := M * cmPrime r,
        hp := Nat.mul_pos hM (cmPrime_pos r),
        hq := Nat.mul_pos hM (cmPrime_pos r) })

def cmRules {M : ℕ} (hM : 0 < M) (prog : Fin M → CMInstr M) : List ProgRule :=
  (List.finRange M).flatMap (cmRulesAt hM prog)

lemma cmRulesAt_mod_M {M : ℕ} (hM : 0 < M) (prog : Fin M → CMInstr M) (q : Fin M)
    {ρ : ProgRule} (hρ : ρ ∈ cmRulesAt hM prog q) (k : ℤ) :
    (ρ.α + (ρ.p : ℤ) * k) % (M : ℤ) = (q.val : ℤ) := by
  have hq0 : (0 : ℤ) ≤ (q.val : ℤ) := Int.natCast_nonneg _
  have hqlt : (q.val : ℤ) < (M : ℤ) := Int.ofNat_lt.mpr q.isLt
  unfold cmRulesAt at hρ
  cases h : prog q with
  | halt => rw [h] at hρ; cases hρ
  | add r n next =>
    rw [h] at hρ
    simp only [List.mem_singleton] at hρ; subst hρ
    dsimp only
    rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt hq0 hqlt]
  | decBranch r posNext zeroNext =>
    rw [h] at hρ
    rcases List.mem_cons.mp hρ with rfl | hmem
    · change ((q.val : ℤ) + ((M * cmPrime r : ℕ) : ℤ) * k) % (M : ℤ) = (q.val : ℤ)
      rw [Nat.cast_mul, mul_assoc, Int.add_mul_emod_self_left, Int.emod_eq_of_lt hq0 hqlt]
    · rcases List.mem_map.mp hmem with ⟨a, _, rfl⟩
      change ((q.val : ℤ) + (M : ℤ) * ((a.val + 1 : ℕ) : ℤ) +
        ((M * cmPrime r : ℕ) : ℤ) * k) % (M : ℤ) = (q.val : ℤ)
      have heq : (q.val : ℤ) + (M : ℤ) * ((a.val + 1 : ℕ) : ℤ) + ((M * cmPrime r : ℕ) : ℤ) * k =
          (q.val : ℤ) + (M : ℤ) * (((a.val + 1 : ℕ) : ℤ) + (cmPrime r : ℤ) * k) := by
        push_cast; ring
      rw [heq, Int.add_mul_emod_self_left, Int.emod_eq_of_lt hq0 hqlt]

lemma cmRulesAt_nodup {M : ℕ} (hM : 0 < M) (prog : Fin M → CMInstr M) (q : Fin M) :
    (cmRulesAt hM prog q).Nodup := by
  unfold cmRulesAt
  cases prog q with
  | halt => exact List.nodup_nil
  | add r k next => exact List.nodup_singleton _
  | decBranch r posNext zeroNext =>
    rw [List.nodup_cons]
    constructor
    · intro hmem
      rcases List.mem_map.mp hmem with ⟨a, _, ha⟩
      have hα := congrArg ProgRule.α ha
      dsimp only at hα
      have : (M : ℤ) * ((a.val + 1 : ℕ) : ℤ) = 0 := by linarith
      have hMne : (M : ℤ) ≠ 0 := ne_of_gt (Int.natCast_pos.mpr hM)
      have : ((a.val + 1 : ℕ) : ℤ) = 0 := (mul_eq_zero.mp this).resolve_left hMne
      omega
    · refine (List.nodup_finRange _).map fun a₁ a₂ ha => ?_
      have hα := congrArg ProgRule.α ha
      dsimp only at hα
      have hMne : (M : ℤ) ≠ 0 := ne_of_gt (Int.natCast_pos.mpr hM)
      have h1 : (M : ℤ) * ((a₁.val + 1 : ℕ) : ℤ) = (M : ℤ) * ((a₂.val + 1 : ℕ) : ℤ) := by linarith
      have h2 := mul_left_cancel₀ hMne h1
      exact Fin.ext (by omega)

lemma cmRules_nodup {M : ℕ} (hM : 0 < M) (prog : Fin M → CMInstr M) :
    (cmRules hM prog).Nodup := by
  unfold cmRules
  rw [List.nodup_flatMap]
  refine ⟨fun q _ => cmRulesAt_nodup hM prog q, ?_⟩
  refine (List.nodup_finRange M).imp_of_mem fun {q₁ q₂} _ _ hne ρ hρ₁ hρ₂ => ?_
  have hm1 := cmRulesAt_mod_M hM prog q₁ hρ₁ 0
  have hm2 := cmRulesAt_mod_M hM prog q₂ hρ₂ 0
  have hval : (q₁.val : ℤ) = (q₂.val : ℤ) := hm1.symm.trans hm2
  exact hne (Fin.ext (Int.ofNat.inj hval))

lemma cmRules_disjointSources {M : ℕ} (hM : 0 < M) (prog : Fin M → CMInstr M) :
    DisjointSources (cmRules hM prog) := by
  intro j₁ j₂ k₁ k₂ heq
  have hnd : (cmRules hM prog).Nodup := cmRules_nodup hM prog
  have hmem₁ : (cmRules hM prog)[j₁] ∈ cmRules hM prog := List.getElem_mem j₁.isLt
  have hmem₂ : (cmRules hM prog)[j₂] ∈ cmRules hM prog := List.getElem_mem j₂.isLt
  rcases List.mem_flatMap.mp hmem₁ with ⟨q₁, _, hρ₁⟩
  rcases List.mem_flatMap.mp hmem₂ with ⟨q₂, _, hρ₂⟩
  have hqeq : q₁ = q₂ := by
    have hm := congrArg (· % (M : ℤ)) heq
    rw [cmRulesAt_mod_M hM prog q₁ hρ₁ k₁, cmRulesAt_mod_M hM prog q₂ hρ₂ k₂] at hm
    exact Fin.ext (Int.ofNat.inj hm)
  subst hqeq
  have hρeq : (cmRules hM prog)[j₁] = (cmRules hM prog)[j₂] := by
    unfold cmRulesAt at hρ₁ hρ₂
    cases hp : prog q₁ with
    | halt => rw [hp] at hρ₁; cases hρ₁
    | add r k next =>
      rw [hp] at hρ₁ hρ₂
      simp only [List.mem_singleton] at hρ₁ hρ₂
      exact hρ₁.trans hρ₂.symm
    | decBranch r posNext zeroNext =>
      rw [hp] at hρ₁ hρ₂
      dsimp only at hρ₁ hρ₂
      have hMne : (M : ℤ) ≠ 0 := ne_of_gt (Int.natCast_pos.mpr hM)
      rcases List.mem_cons.mp hρ₁ with h1 | h1 <;> rcases List.mem_cons.mp hρ₂ with h2 | h2
      · exact h1.trans h2.symm
      · rcases List.mem_map.mp h2 with ⟨a₂, _, ha₂⟩
        rw [h1, ← ha₂] at heq
        dsimp only at heq
        have hmul : (M : ℤ) * ((cmPrime r : ℤ) * k₁) =
            (M : ℤ) * (((a₂.val + 1 : ℕ) : ℤ) + (cmPrime r : ℤ) * k₂) := by
          push_cast at heq ⊢; linarith
        have hc := mul_left_cancel₀ hMne hmul
        have hmod := congrArg (· % (cmPrime r : ℤ)) hc
        rw [Int.mul_emod_right, Int.add_mul_emod_self_left,
          Int.emod_eq_of_lt (by omega) (by have := a₂.isLt; have := cmPrime_pos r; omega)] at hmod
        omega
      · rcases List.mem_map.mp h1 with ⟨a₁, _, ha₁⟩
        rw [← ha₁, h2] at heq
        dsimp only at heq
        have hmul : (M : ℤ) * (((a₁.val + 1 : ℕ) : ℤ) + (cmPrime r : ℤ) * k₁) =
            (M : ℤ) * ((cmPrime r : ℤ) * k₂) := by
          push_cast at heq ⊢; linarith
        have hc := mul_left_cancel₀ hMne hmul
        have hmod := congrArg (· % (cmPrime r : ℤ)) hc
        rw [Int.mul_emod_right, Int.add_mul_emod_self_left,
          Int.emod_eq_of_lt (by omega) (by have := a₁.isLt; have := cmPrime_pos r; omega)] at hmod
        omega
      · rcases List.mem_map.mp h1 with ⟨a₁, _, ha₁⟩
        rcases List.mem_map.mp h2 with ⟨a₂, _, ha₂⟩
        rw [← ha₁, ← ha₂] at heq
        dsimp only at heq
        have hmul : (M : ℤ) * (((a₁.val + 1 : ℕ) : ℤ) + (cmPrime r : ℤ) * k₁) =
            (M : ℤ) * (((a₂.val + 1 : ℕ) : ℤ) + (cmPrime r : ℤ) * k₂) := by
          push_cast at heq ⊢; linarith
        have hc := mul_left_cancel₀ hMne hmul
        have hmod := congrArg (· % (cmPrime r : ℤ)) hc
        rw [Int.add_mul_emod_self_left, Int.add_mul_emod_self_left,
          Int.emod_eq_of_lt (by omega) (by have := a₁.isLt; have := cmPrime_pos r; omega),
          Int.emod_eq_of_lt (by omega) (by have := a₂.isLt; have := cmPrime_pos r; omega)] at hmod
        have haeq : a₁ = a₂ := Fin.ext (by omega)
        rw [← ha₁, ← ha₂, haeq]
  exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hρeq)

lemma cmRules_notInSources {M : ℕ} (hM : 0 < M) (prog : Fin M → CMInstr M)
    (cfg : CMCfg M) (hhalt : prog cfg.1 = .halt) :
    NotInSources (cmRules hM prog) (encCM cfg : ℤ) := by
  intro j k heq
  have hmem : (cmRules hM prog)[j] ∈ cmRules hM prog := List.getElem_mem j.isLt
  rcases List.mem_flatMap.mp hmem with ⟨q, _, hρ⟩
  have hm := congrArg (· % (M : ℤ)) heq
  rw [cmRulesAt_mod_M hM prog q hρ k] at hm
  have hm2 : (encCM cfg : ℤ) % (M : ℤ) = (cfg.1.val : ℤ) := by
    simp only [encCM, Nat.cast_add, Nat.cast_mul, Int.add_mul_emod_self_left]
    exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr cfg.1.isLt)
  rw [hm2] at hm
  have hqeq : q = cfg.1 := Fin.ext (Int.ofNat.inj hm.symm)
  subst hqeq
  unfold cmRulesAt at hρ
  rw [hhalt] at hρ
  cases hρ

lemma fwdStep_of_cmStep {M : ℕ} (hM : 0 < M) (prog : Fin M → CMInstr M)
    {cfg cfg' : CMCfg M} (hstep : cmStep prog cfg = some cfg') :
    FwdStep (cmRules hM prog) (encCM cfg : ℤ) (encCM cfg' : ℤ) := by
  have mem_to_fwd : ∀ ρ ∈ cmRulesAt hM prog cfg.1, ∀ k : ℤ,
      (encCM cfg : ℤ) = ρ.α + (ρ.p : ℤ) * k →
      (encCM cfg' : ℤ) = ρ.β + (ρ.q : ℤ) * k →
      FwdStep (cmRules hM prog) (encCM cfg : ℤ) (encCM cfg' : ℤ) := by
    intro ρ hρ k h1 h2
    have hmem : ρ ∈ cmRules hM prog := List.mem_flatMap.mpr ⟨cfg.1, List.mem_finRange cfg.1, hρ⟩
    obtain ⟨idx, hlt, hget⟩ := List.mem_iff_getElem.mp hmem
    exact ⟨⟨idx, hlt⟩, k, hget.symm ▸ h1, hget.symm ▸ h2⟩
  unfold cmStep at hstep
  cases hp : prog cfg.1 with
  | halt => rw [hp] at hstep; cases hstep
  | add r k next =>
    rw [hp] at hstep; dsimp only at hstep
    cases hstep
    apply mem_to_fwd
      { α := (cfg.1.val : ℤ), p := M, β := (next.val : ℤ), q := M * cmPrime r ^ k,
        hp := hM, hq := Nat.mul_pos hM (pow_pos (cmPrime_pos r) k) }
      (by simp [cmRulesAt, hp]) (encCounters cfg.2 : ℤ)
    · simp [encCM]
    · simp only [encCM, encCounters_update_add, Nat.cast_add, Nat.cast_mul, Nat.cast_pow]; ring
  | decBranch r posNext zeroNext =>
    rw [hp] at hstep; dsimp only at hstep
    by_cases hpos : 0 < cfg.2 r
    · rw [if_pos hpos] at hstep; cases hstep
      apply mem_to_fwd
        { α := (cfg.1.val : ℤ), p := M * cmPrime r, β := (posNext.val : ℤ), q := M,
          hp := Nat.mul_pos hM (cmPrime_pos r), hq := hM }
        (by simp [cmRulesAt, hp]) (encCounters (Function.update cfg.2 r (cfg.2 r - 1)) : ℤ)
      · have hsub := encCounters_update_sub cfg.2 r hpos
        simp only [encCM, ← hsub, Nat.cast_add, Nat.cast_mul]; ring
      · simp [encCM]
    · rw [if_neg hpos] at hstep; cases hstep
      have hndvd : ¬ cmPrime r ∣ encCounters cfg.2 := by
        rw [cmPrime_dvd_encCounters_iff]; exact hpos
      have hrem_pos : 0 < encCounters cfg.2 % cmPrime r :=
        Nat.pos_of_ne_zero (fun h0 => hndvd (Nat.dvd_of_mod_eq_zero h0))
      have hrem_lt : encCounters cfg.2 % cmPrime r < cmPrime r :=
        Nat.mod_lt _ (cmPrime_pos r)
      let a : Fin (cmPrime r - 1) := ⟨encCounters cfg.2 % cmPrime r - 1, by omega⟩
      have ha_val : a.val + 1 = encCounters cfg.2 % cmPrime r := by dsimp [a]; omega
      have hdiv_mod : encCounters cfg.2 = cmPrime r * (encCounters cfg.2 / cmPrime r) + (a.val + 1) := by
        rw [ha_val]; exact (Nat.div_add_mod _ _).symm
      apply mem_to_fwd
        { α := (cfg.1.val : ℤ) + (M : ℤ) * ((a.val + 1 : ℕ) : ℤ),
          p := M * cmPrime r,
          β := (zeroNext.val : ℤ) + (M : ℤ) * ((a.val + 1 : ℕ) : ℤ),
          q := M * cmPrime r,
          hp := Nat.mul_pos hM (cmPrime_pos r),
          hq := Nat.mul_pos hM (cmPrime_pos r) }
        (by
          unfold cmRulesAt; rw [hp]; dsimp only
          exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨a, List.mem_finRange a, rfl⟩))
        (encCounters cfg.2 / cmPrime r : ℤ)
      · conv_lhs => dsimp only [encCM]; rw [hdiv_mod]
        push_cast; ring
      · conv_lhs => dsimp only [encCM]; rw [hdiv_mod]
        push_cast; ring

lemma fwdStep_encCM_iff {M : ℕ} (hM : 0 < M) (prog : Fin M → CMInstr M)
    (cfg : CMCfg M) (y : ℤ) :
    FwdStep (cmRules hM prog) (encCM cfg : ℤ) y ↔
      ∃ cfg', cmStep prog cfg = some cfg' ∧ y = (encCM cfg' : ℤ) := by
  constructor
  · intro hf
    cases hs : cmStep prog cfg with
    | none =>
      exfalso
      have hhalt : prog cfg.1 = .halt := by
        unfold cmStep at hs
        cases hp : prog cfg.1 with
        | halt => rfl
        | add _ _ _ => rw [hp] at hs; cases hs
        | decBranch _ _ _ => rw [hp] at hs; dsimp only at hs; split_ifs at hs
      exact not_fwdStep_of_notInSources (cmRules_notInSources hM prog cfg hhalt) hf
    | some cfg' =>
      refine ⟨cfg', rfl, ?_⟩
      exact fwdStep_deterministic (cmRules_disjointSources hM prog) hf
        (fwdStep_of_cmStep hM prog hs)
  · rintro ⟨cfg', hstep, rfl⟩
    exact fwdStep_of_cmStep hM prog hstep

theorem cm_ruleEquiv_iff {M : ℕ} (hM : 0 < M) (prog : Fin M → CMInstr M)
    (initCfg haltCfg : CMCfg M) (hhalt : prog haltCfg.1 = .halt) :
    RuleEquiv (cmRules hM prog) (encCM initCfg : ℤ) (encCM haltCfg : ℤ) ↔
      StateTransition.Reaches (cmStep prog) initCfg haltCfg := by
  rw [ruleEquiv_sink_iff _ _ (cmRules_disjointSources hM prog)
    (cmRules_notInSources hM prog haltCfg hhalt)]
  constructor
  · intro h
    suffices ∀ x y, Relation.ReflTransGen (FwdStep (cmRules hM prog)) x y →
        ∀ a b : CMCfg M, x = (encCM a : ℤ) → y = (encCM b : ℤ) →
        StateTransition.Reaches (cmStep prog) a b from
      this _ _ h initCfg haltCfg rfl rfl
    intro x y hxy
    induction hxy using Relation.ReflTransGen.head_induction_on with
    | refl =>
      intro a b ha hb
      have heq : encCM a = encCM b := Int.ofNat.inj (ha.symm.trans hb)
      rw [encCM_injective hM heq]; exact Relation.ReflTransGen.refl
    | head hstep _ ih =>
      intro a b ha hb
      subst ha
      obtain ⟨a', hsa', rfl⟩ := (fwdStep_encCM_iff hM prog a _).mp hstep
      exact Relation.ReflTransGen.head hsa' (ih a' b rfl hb)
  · clear hhalt
    intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih => exact ih.tail (fwdStep_of_cmStep hM prog hstep)

/-! ### Part 3C: Compiling `PartrecToTM2` (Finite Support `codeSupp`) into a 5-Counter Machine -/

open Turing Turing.PartrecToTM2 in
def gammaDigit : Γ' → ℕ
  | .consₗ => 1
  | .cons => 2
  | .bit0 => 3
  | .bit1 => 4

open Turing Turing.PartrecToTM2 in
def gammaDigitFin : Γ' → Fin 5
  | .consₗ => 1
  | .cons => 2
  | .bit0 => 3
  | .bit1 => 4

open Turing Turing.PartrecToTM2 in
def ofDigit : Fin 5 → Option Γ'
  | 0 => none
  | 1 => some .consₗ
  | 2 => some .cons
  | 3 => some .bit0
  | 4 => some .bit1

open Turing Turing.PartrecToTM2 in
lemma ofDigit_gammaDigitFin (x : Γ') : ofDigit (gammaDigitFin x) = some x := by
  cases x <;> rfl

open Turing Turing.PartrecToTM2 in
lemma gammaDigitFin_val (x : Γ') : (gammaDigitFin x).val = gammaDigit x := by
  cases x <;> rfl

open Turing Turing.PartrecToTM2 in
lemma gammaDigit_pos (x : Γ') : 0 < gammaDigit x := by
  cases x <;> decide

open Turing Turing.PartrecToTM2 in
lemma gammaDigit_lt5 (x : Γ') : gammaDigit x < 5 := by
  cases x <;> decide

open Turing Turing.PartrecToTM2 in
lemma gammaDigit_inj : Function.Injective gammaDigit := by
  intro a b h; cases a <;> cases b <;> simp_all [gammaDigit]

open Turing Turing.PartrecToTM2 in
def encStack : List Γ' → ℕ
  | [] => 0
  | x :: xs => 5 * encStack xs + gammaDigit x

open Turing Turing.PartrecToTM2 in
lemma encStack_injective : Function.Injective encStack := by
  intro l₁
  induction l₁ with
  | nil =>
    intro l₂ h
    cases l₂ with
    | nil => rfl
    | cons y ys =>
      simp only [encStack] at h
      have := gammaDigit_pos y; omega
  | cons x xs ih =>
    intro l₂ h
    cases l₂ with
    | nil =>
      simp only [encStack] at h
      have := gammaDigit_pos x; omega
    | cons y ys =>
      simp only [encStack] at h
      have hx := gammaDigit_lt5 x
      have hy := gammaDigit_lt5 y
      have hmod : gammaDigit x = gammaDigit y := by omega
      have hdiv : encStack xs = encStack ys := by omega
      rw [gammaDigit_inj hmod, ih hdiv]

open Turing Turing.PartrecToTM2 in
def stackIdx : K' → Fin 5
  | .main => 0
  | .rev => 1
  | .aux => 2
  | .stack => 3

open Turing Turing.PartrecToTM2 in
lemma stackIdx_ne4 (k : K') : stackIdx k ≠ 4 := by
  cases k <;> decide

open Turing Turing.PartrecToTM2 in
def encStacks (stk : K' → List Γ') : Fin 5 → ℕ
  | 0 => encStack (stk .main)
  | 1 => encStack (stk .rev)
  | 2 => encStack (stk .aux)
  | 3 => encStack (stk .stack)
  | 4 => 0

open Turing Turing.PartrecToTM2 in
lemma encStacks_apply (stk : K' → List Γ') (k : K') :
    encStacks stk (stackIdx k) = encStack (stk k) := by
  cases k <;> rfl

open Turing Turing.PartrecToTM2 in
lemma encStacks_four (stk : K' → List Γ') : encStacks stk 4 = 0 := rfl

open Turing Turing.PartrecToTM2 in
lemma encStacks_update (stk : K' → List Γ') (k : K') (L : List Γ') :
    Function.update (encStacks stk) (stackIdx k) (encStack L) =
      encStacks (Function.update stk k L) := by
  funext r
  cases k <;> fin_cases r <;> rfl

open Turing Turing.PartrecToTM2 in
lemma encStacks_injective : Function.Injective encStacks := by
  intro s₁ s₂ h
  funext k
  have hk := congrFun h (stackIdx k)
  rw [encStacks_apply, encStacks_apply] at hk
  exact encStack_injective hk

/-- Micro-execution phases for simulating a single `TM2.Stmt` on a 5-counter machine. -/
inductive Phase
  | run
  | pushLoop
  | pushInc
  | pushAdd
  | pushRest
  | pushRestInc
  | div (k : Fin 5)
  | divInc
  | popRest (d : Fin 5)
  | popRestInc (d : Fin 5)
  | peekAdd (d : Fin 5)
  | peekRest (d : Fin 5)
  | peekRestInc (d : Fin 5)
  deriving DecidableEq

def phaseToFin : Phase → Fin 37
  | .run => ⟨0, by omega⟩
  | .pushLoop => ⟨1, by omega⟩
  | .pushInc => ⟨2, by omega⟩
  | .pushAdd => ⟨3, by omega⟩
  | .pushRest => ⟨4, by omega⟩
  | .pushRestInc => ⟨5, by omega⟩
  | .divInc => ⟨6, by omega⟩
  | .div k => ⟨7 + k.val, by omega⟩
  | .popRest d => ⟨12 + d.val, by omega⟩
  | .popRestInc d => ⟨17 + d.val, by omega⟩
  | .peekAdd d => ⟨22 + d.val, by omega⟩
  | .peekRest d => ⟨27 + d.val, by omega⟩
  | .peekRestInc d => ⟨32 + d.val, by omega⟩

def finToPhase (i : Fin 37) : Phase :=
  if h0 : i.val = 0 then .run
  else if h1 : i.val = 1 then .pushLoop
  else if h2 : i.val = 2 then .pushInc
  else if h3 : i.val = 3 then .pushAdd
  else if h4 : i.val = 4 then .pushRest
  else if h5 : i.val = 5 then .pushRestInc
  else if h6 : i.val = 6 then .divInc
  else if h7 : i.val < 12 then .div ⟨i.val - 7, by omega⟩
  else if h8 : i.val < 17 then .popRest ⟨i.val - 12, by omega⟩
  else if h9 : i.val < 22 then .popRestInc ⟨i.val - 17, by omega⟩
  else if h10 : i.val < 27 then .peekAdd ⟨i.val - 22, by omega⟩
  else if h11 : i.val < 32 then .peekRest ⟨i.val - 27, by omega⟩
  else .peekRestInc ⟨i.val - 32, by omega⟩

def phaseEquiv : Phase ≃ Fin 37 where
  toFun := phaseToFin
  invFun := finToPhase
  left_inv p := by
    cases p with
    | div k => fin_cases k <;> rfl
    | popRest d => fin_cases d <;> rfl
    | popRestInc d => fin_cases d <;> rfl
    | peekAdd d => fin_cases d <;> rfl
    | peekRest d => fin_cases d <;> rfl
    | peekRestInc d => fin_cases d <;> rfl
    | _ => rfl
  right_inv i := by
    fin_cases i <;> rfl

instance : Fintype Phase := Fintype.ofEquiv (Fin 37) phaseEquiv.symm

/-- Active-only step sequence for deterministic cancellation. -/
inductive ActiveRun {M : ℕ} (prog : Fin M → CMInstr M) (isActive : Fin M → Prop) :
    ℕ → CMCfg M → CMCfg M → Prop
  | zero (x) : ActiveRun prog isActive 0 x x
  | step {n x y z} : isActive x.1 → cmStep prog x = some y →
      ActiveRun prog isActive n y z → ActiveRun prog isActive (n + 1) x z

lemma ActiveRun.trans {M : ℕ} {prog : Fin M → CMInstr M} {isActive : Fin M → Prop}
    {m n : ℕ} {x y z : CMCfg M}
    (h₁ : ActiveRun prog isActive m x y) (h₂ : ActiveRun prog isActive n y z) :
    ActiveRun prog isActive (m + n) x z := by
  induction h₁ with
  | zero _ => simpa using h₂
  | step hact hs _ ih =>
    rw [Nat.succ_add]
    exact ActiveRun.step hact hs (ih h₂)

lemma ActiveRun.toReaches {M : ℕ} {prog : Fin M → CMInstr M} {isActive : Fin M → Prop}
    {n : ℕ} {x y : CMCfg M} (h : ActiveRun prog isActive n x y) :
    StateTransition.Reaches (cmStep prog) x y := by
  induction h with
  | zero _ => exact Relation.ReflTransGen.refl
  | step _ hs _ ih => exact Relation.ReflTransGen.head hs ih

/-- Counted reachability for strong induction on step count. -/
inductive CMRunIn {M : ℕ} (prog : Fin M → CMInstr M) : ℕ → CMCfg M → CMCfg M → Prop
  | zero (x) : CMRunIn prog 0 x x
  | step {n x y z} : cmStep prog x = some y → CMRunIn prog n y z → CMRunIn prog (n + 1) x z

lemma reaches_iff_exists_cmRunIn {M : ℕ} (prog : Fin M → CMInstr M) (x y : CMCfg M) :
    StateTransition.Reaches (cmStep prog) x y ↔ ∃ n, CMRunIn prog n x y := by
  constructor
  · intro h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨0, CMRunIn.zero _⟩
    | head hs _ ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨n + 1, CMRunIn.step hs hn⟩
  · rintro ⟨n, hn⟩
    induction hn with
    | zero _ => exact Relation.ReflTransGen.refl
    | step hs _ ih => exact Relation.ReflTransGen.head hs ih

lemma activeRun_cancel {M : ℕ} {prog : Fin M → CMInstr M} {isActive : Fin M → Prop}
    {k N : ℕ} {x y z : CMCfg M}
    (hact : ActiveRun prog isActive k x y) (hrun : CMRunIn prog N x z) (hz : ¬ isActive z.1) :
    k ≤ N ∧ CMRunIn prog (N - k) y z := by
  induction hact generalizing N with
  | zero _ => exact ⟨Nat.zero_le N, by simpa using hrun⟩
  | @step m a b c ha hs hrest ih =>
    cases hrun with
    | zero => exact (hz ha).elim
    | @step N' _ b' _ hs' hrest' =>
      have hb : b' = b := Option.some.inj (hs'.symm.trans hs)
      subst hb
      obtain ⟨hle, hrem⟩ := ih hrest'
      exact ⟨Nat.succ_le_succ hle, by simpa [Nat.succ_sub_succ] using hrem⟩

/-! ### Helper closure lemmas for `TM2.stmts₁` and `TM2.SupportsStmt` -/

open scoped Classical in
lemma tm2_self_mem_stmts₁ {K : Type*} {Γ : K → Type*} {Λ σ : Type*}
    (q : Turing.TM2.Stmt Γ Λ σ) : q ∈ Turing.TM2.stmts₁ q := by
  cases q <;> simp [Turing.TM2.stmts₁]

open scoped Classical in
lemma tm2_stmts₁_trans {K : Type*} {Γ : K → Type*} {Λ σ : Type*} :
    ∀ {q q' : Turing.TM2.Stmt Γ Λ σ}, q' ∈ Turing.TM2.stmts₁ q →
      Turing.TM2.stmts₁ q' ⊆ Turing.TM2.stmts₁ q := by
  intro q
  induction q with
  | push _ _ q ih =>
    intro q' hq'
    rcases Finset.mem_insert.mp hq' with rfl | h
    · exact Finset.Subset.refl _
    · exact (ih h).trans (Finset.subset_insert _ _)
  | peek _ _ q ih =>
    intro q' hq'
    rcases Finset.mem_insert.mp hq' with rfl | h
    · exact Finset.Subset.refl _
    · exact (ih h).trans (Finset.subset_insert _ _)
  | pop _ _ q ih =>
    intro q' hq'
    rcases Finset.mem_insert.mp hq' with rfl | h
    · exact Finset.Subset.refl _
    · exact (ih h).trans (Finset.subset_insert _ _)
  | load _ q ih =>
    intro q' hq'
    rcases Finset.mem_insert.mp hq' with rfl | h
    · exact Finset.Subset.refl _
    · exact (ih h).trans (Finset.subset_insert _ _)
  | branch _ q₁ q₂ ih₁ ih₂ =>
    intro q' hq'
    rcases Finset.mem_insert.mp hq' with rfl | h
    · exact Finset.Subset.refl _
    · rcases Finset.mem_union.mp h with h | h
      · exact (ih₁ h).trans (Finset.subset_union_left.trans (Finset.subset_insert _ _))
      · exact (ih₂ h).trans (Finset.subset_union_right.trans (Finset.subset_insert _ _))
  | goto _ =>
    intro q' hq'
    rw [Finset.mem_singleton.mp hq']
  | halt =>
    intro q' hq'
    rw [Finset.mem_singleton.mp hq']

open scoped Classical in
lemma tm2_supportsStmt_of_mem_stmts₁ {K : Type*} {Γ : K → Type*} {Λ σ : Type*}
    {S : Finset Λ} :
    ∀ {q q' : Turing.TM2.Stmt Γ Λ σ}, Turing.TM2.SupportsStmt S q →
      q' ∈ Turing.TM2.stmts₁ q → Turing.TM2.SupportsStmt S q' := by
  intro q
  induction q with
  | push _ _ q ih =>
    intro q' hsup hq'
    rcases Finset.mem_insert.mp hq' with rfl | h
    · exact hsup
    · exact ih hsup h
  | peek _ _ q ih =>
    intro q' hsup hq'
    rcases Finset.mem_insert.mp hq' with rfl | h
    · exact hsup
    · exact ih hsup h
  | pop _ _ q ih =>
    intro q' hsup hq'
    rcases Finset.mem_insert.mp hq' with rfl | h
    · exact hsup
    · exact ih hsup h
  | load _ q ih =>
    intro q' hsup hq'
    rcases Finset.mem_insert.mp hq' with rfl | h
    · exact hsup
    · exact ih hsup h
  | branch _ q₁ q₂ ih₁ ih₂ =>
    intro q' hsup hq'
    rcases Finset.mem_insert.mp hq' with rfl | h
    · exact hsup
    · rcases Finset.mem_union.mp h with h | h
      · exact ih₁ hsup.1 h
      · exact ih₂ hsup.2 h
  | goto _ =>
    intro q' hsup hq'
    rw [Finset.mem_singleton.mp hq']; exact hsup
  | halt =>
    intro q' hsup hq'
    rw [Finset.mem_singleton.mp hq']; exact hsup

/-! ### Explicit Compilation of `PartrecToTM2.tr` on `codeSupp c .halt` to a 5-Counter Machine -/

section TM2Compile

open scoped Classical
open Turing Turing.PartrecToTM2

abbrev RawStmt := Turing.TM2.Stmt (fun _ : K' => Γ') Λ' (Option Γ')
abbrev RawCfg := Turing.TM2.Cfg (fun _ : K' => Γ') Λ' (Option Γ')

variable (c : Turing.ToPartrec.Code)

noncomputable def suppL : Finset Λ' := codeSupp c Cont'.halt

noncomputable def suppSt : Finset RawStmt :=
  (suppL c).biUnion fun q => Turing.TM2.stmts₁ (tr q : RawStmt)

lemma tr_mem_suppSt {q : Λ'} (hq : q ∈ suppL c) : (tr q : RawStmt) ∈ suppSt c :=
  Finset.mem_biUnion.mpr ⟨q, hq, tm2_self_mem_stmts₁ _⟩

lemma suppSt_closed {st st' : RawStmt} (hst : st ∈ suppSt c) (hsub : st' ∈ Turing.TM2.stmts₁ st) :
    st' ∈ suppSt c := by
  rcases Finset.mem_biUnion.mp hst with ⟨q, hq, hmq⟩
  exact Finset.mem_biUnion.mpr ⟨q, hq, tm2_stmts₁_trans hmq hsub⟩

lemma suppSt_supports {st : RawStmt} (hst : st ∈ suppSt c) :
    Turing.TM2.SupportsStmt (suppL c) st := by
  rcases Finset.mem_biUnion.mp hst with ⟨q, hq, hmq⟩
  have hsup : Turing.TM2.SupportsStmt (suppL c) (tr q : RawStmt) :=
    codeSupp_supports (Finset.Subset.refl _) q hq
  exact tm2_supportsStmt_of_mem_stmts₁ hsup hmq

lemma init_label_mem_suppL : trNormal c Cont'.halt ∈ suppL c :=
  codeSupp_self c Cont'.halt (trStmts₁_self _)

abbrev TM2CMState (c : Turing.ToPartrec.Code) :=
  Option Γ' ⊕ ({ s : RawStmt // s ∈ suppSt c } × Option Γ' × Phase)

noncomputable def tm2Card : ℕ := Fintype.card (TM2CMState c)

lemma tm2Card_pos : 0 < tm2Card c :=
  @Fintype.card_pos (TM2CMState c) _ ⟨Sum.inl none⟩

noncomputable def tm2Equiv : TM2CMState c ≃ Fin (tm2Card c) :=
  Fintype.equivFin (TM2CMState c)

noncomputable def tm2ActiveState (st : RawStmt) (hst : st ∈ suppSt c) (v : Option Γ') (ph : Phase) :
    Fin (tm2Card c) :=
  tm2Equiv c (Sum.inr (⟨st, hst⟩, v, ph))

noncomputable def tm2HaltedState (v : Option Γ') : Fin (tm2Card c) :=
  tm2Equiv c (Sum.inl v)

def tm2IsActive (i : Fin (tm2Card c)) : Prop :=
  ((tm2Equiv c).symm i).isRight

lemma tm2IsActive_active (st : RawStmt) (hst : st ∈ suppSt c) (v : Option Γ') (ph : Phase) :
    tm2IsActive c (tm2ActiveState c st hst v ph) := by
  simp [tm2IsActive, tm2ActiveState]

lemma tm2IsActive_halted (v : Option Γ') : ¬ tm2IsActive c (tm2HaltedState c v) := by
  simp [tm2IsActive, tm2HaltedState]

noncomputable def tm2ProgState : TM2CMState c → CMInstr (tm2Card c)
  | Sum.inl _ => .halt
  | Sum.inr (⟨st, hst⟩, v, ph) =>
    match st, hst, ph with
    | .load a q, hst, .run =>
      .add 4 0 (tm2ActiveState c q (suppSt_closed c hst (by simp [Turing.TM2.stmts₁, tm2_self_mem_stmts₁])) (a v) .run)
    | .branch f q₁ q₂, hst, .run =>
      if f v then
        .add 4 0 (tm2ActiveState c q₁ (suppSt_closed c hst (by simp [Turing.TM2.stmts₁, tm2_self_mem_stmts₁])) v .run)
      else
        .add 4 0 (tm2ActiveState c q₂ (suppSt_closed c hst (by simp [Turing.TM2.stmts₁, tm2_self_mem_stmts₁])) v .run)
    | .goto f, hst, .run =>
      have hf : f v ∈ suppL c := suppSt_supports c hst v
      .add 4 0 (tm2ActiveState c (tr (f v)) (tr_mem_suppSt c hf) v .run)
    | .halt, _, .run =>
      .add 4 0 (tm2HaltedState c v)
    | .push k f q, hst, .run =>
      .add 4 0 (tm2ActiveState c (.push k f q) hst v .pushLoop)
    | .push k f q, hst, .pushLoop =>
      .decBranch (stackIdx k) (tm2ActiveState c (.push k f q) hst v .pushInc)
        (tm2ActiveState c (.push k f q) hst v .pushAdd)
    | .push k f q, hst, .pushInc =>
      .add 4 5 (tm2ActiveState c (.push k f q) hst v .pushLoop)
    | .push k f q, hst, .pushAdd =>
      .add 4 (gammaDigit (f v)) (tm2ActiveState c (.push k f q) hst v .pushRest)
    | .push k f q, hst, .pushRest =>
      .decBranch 4 (tm2ActiveState c (.push k f q) hst v .pushRestInc)
        (tm2ActiveState c q (suppSt_closed c hst (by simp [Turing.TM2.stmts₁, tm2_self_mem_stmts₁])) v .run)
    | .push k f q, hst, .pushRestInc =>
      .add (stackIdx k) 1 (tm2ActiveState c (.push k f q) hst v .pushRest)
    | .pop k f q, hst, .run =>
      .add 4 0 (tm2ActiveState c (.pop k f q) hst v (.div 0))
    | .pop k f q, hst, .div j =>
      if hj : j.val < 4 then
        .decBranch (stackIdx k) (tm2ActiveState c (.pop k f q) hst v (.div ⟨j.val + 1, by omega⟩))
          (tm2ActiveState c (.pop k f q) hst v (.popRest j))
      else
        .decBranch (stackIdx k) (tm2ActiveState c (.pop k f q) hst v .divInc)
          (tm2ActiveState c (.pop k f q) hst v (.popRest j))
    | .pop k f q, hst, .divInc =>
      .add 4 1 (tm2ActiveState c (.pop k f q) hst v (.div 0))
    | .pop k f q, hst, .popRest d =>
      .decBranch 4 (tm2ActiveState c (.pop k f q) hst v (.popRestInc d))
        (tm2ActiveState c q (suppSt_closed c hst (by simp [Turing.TM2.stmts₁, tm2_self_mem_stmts₁]))
          (f v (ofDigit d)) .run)
    | .pop k f q, hst, .popRestInc d =>
      .add (stackIdx k) 1 (tm2ActiveState c (.pop k f q) hst v (.popRest d))
    | .peek k f q, hst, .run =>
      .add 4 0 (tm2ActiveState c (.peek k f q) hst v (.div 0))
    | .peek k f q, hst, .div j =>
      if hj : j.val < 4 then
        .decBranch (stackIdx k) (tm2ActiveState c (.peek k f q) hst v (.div ⟨j.val + 1, by omega⟩))
          (tm2ActiveState c (.peek k f q) hst v (.peekAdd j))
      else
        .decBranch (stackIdx k) (tm2ActiveState c (.peek k f q) hst v .divInc)
          (tm2ActiveState c (.peek k f q) hst v (.peekAdd j))
    | .peek k f q, hst, .divInc =>
      .add 4 1 (tm2ActiveState c (.peek k f q) hst v (.div 0))
    | .peek k f q, hst, .peekAdd d =>
      .add (stackIdx k) d.val (tm2ActiveState c (.peek k f q) hst v (.peekRest d))
    | .peek k f q, hst, .peekRest d =>
      .decBranch 4 (tm2ActiveState c (.peek k f q) hst v (.peekRestInc d))
        (tm2ActiveState c q (suppSt_closed c hst (by simp [Turing.TM2.stmts₁, tm2_self_mem_stmts₁]))
          (f v (ofDigit d)) .run)
    | .peek k f q, hst, .peekRestInc d =>
      .add (stackIdx k) 5 (tm2ActiveState c (.peek k f q) hst v (.peekRest d))
    | _, _, _ => .halt

noncomputable def tm2Prog : Fin (tm2Card c) → CMInstr (tm2Card c) :=
  fun i => tm2ProgState c ((tm2Equiv c).symm i)

lemma tm2Prog_active (st : RawStmt) (hst : st ∈ suppSt c) (v : Option Γ') (ph : Phase) :
    tm2Prog c (tm2ActiveState c st hst v ph) = tm2ProgState c (Sum.inr (⟨st, hst⟩, v, ph)) := by
  simp [tm2Prog, tm2ActiveState]

lemma tm2Prog_halted (v : Option Γ') : tm2Prog c (tm2HaltedState c v) = .halt := by
  simp [tm2Prog, tm2HaltedState, tm2ProgState]

/-- Micro-loop lemmas for `push`, `pop`, `peek`. -/
lemma pushLoop_run (k : K') (f : Option Γ' → Γ') (q : RawStmt)
    (hst : Turing.TM2.Stmt.push k f q ∈ suppSt c) (v : Option Γ') :
    ∀ (n acc : ℕ) (cnt : Fin 5 → ℕ), cnt (stackIdx k) = n → cnt 4 = acc →
      ∃ steps, ActiveRun (tm2Prog c) (tm2IsActive c) steps
        (tm2ActiveState c (.push k f q) hst v .pushLoop, cnt)
        (tm2ActiveState c (.push k f q) hst v .pushAdd,
          Function.update (Function.update cnt (stackIdx k) 0) 4 (acc + 5 * n)) := by
  intro n
  induction n with
  | zero =>
    intro acc cnt hcr hc4
    refine ⟨1, ActiveRun.step (tm2IsActive_active c _ _ _ _) ?_ (ActiveRun.zero _)⟩
    simp only [cmStep, tm2Prog_active, tm2ProgState, hcr, lt_self_iff_false, ↓reduceIte]
    congr 2; funext r
    by_cases h4 : r = 4
    · subst h4; simp [hc4]
    · by_cases hk : r = stackIdx k
      · subst hk; simp [h4, hcr]
      · simp [h4, hk]
  | succ m ih =>
    intro acc cnt hcr hc4
    have hstep1 : cmStep (tm2Prog c) (tm2ActiveState c (.push k f q) hst v .pushLoop, cnt) =
        some (tm2ActiveState c (.push k f q) hst v .pushInc, Function.update cnt (stackIdx k) m) := by
      simp [cmStep, tm2Prog_active, tm2ProgState, hcr]
    have hne : (stackIdx k) ≠ 4 := stackIdx_ne4 k
    have hstep2 : cmStep (tm2Prog c)
        (tm2ActiveState c (.push k f q) hst v .pushInc, Function.update cnt (stackIdx k) m) =
        some (tm2ActiveState c (.push k f q) hst v .pushLoop,
          Function.update (Function.update cnt (stackIdx k) m) 4 (acc + 5)) := by
      simp [cmStep, tm2Prog_active, tm2ProgState, Function.update_of_ne hne.symm, hc4]
    let cnt' := Function.update (Function.update cnt (stackIdx k) m) 4 (acc + 5)
    have hcr' : cnt' (stackIdx k) = m := by simp [cnt', Function.update_of_ne hne]
    have hc4' : cnt' 4 = acc + 5 := by simp [cnt']
    obtain ⟨s, hs⟩ := ih (acc + 5) cnt' hcr' hc4'
    have hcnt_eq : Function.update (Function.update cnt' (stackIdx k) 0) 4 (acc + 5 + 5 * m) =
        Function.update (Function.update cnt (stackIdx k) 0) 4 (acc + 5 * (m + 1)) := by
      funext r
      by_cases h4 : r = 4
      · subst h4; simp [cnt']; omega
      · by_cases hk : r = stackIdx k
        · subst hk; simp [cnt', h4]
        · simp [cnt', h4, hk]
    rw [hcnt_eq] at hs
    exact ⟨s + 2, ActiveRun.step (tm2IsActive_active c _ _ _ _) hstep1
      (ActiveRun.step (tm2IsActive_active c _ _ _ _) hstep2 hs)⟩

lemma pushRest_run (k : K') (f : Option Γ' → Γ') (q : RawStmt)
    (hst : Turing.TM2.Stmt.push k f q ∈ suppSt c) (v : Option Γ')
    (hq : q ∈ suppSt c) :
    ∀ (n acc : ℕ) (cnt : Fin 5 → ℕ), cnt 4 = n → cnt (stackIdx k) = acc →
      ∃ steps, ActiveRun (tm2Prog c) (tm2IsActive c) steps
        (tm2ActiveState c (.push k f q) hst v .pushRest, cnt)
        (tm2ActiveState c q hq v .run,
          Function.update (Function.update cnt 4 0) (stackIdx k) (acc + n)) := by
  intro n
  induction n with
  | zero =>
    intro acc cnt hc4 hcr
    refine ⟨1, ActiveRun.step (tm2IsActive_active c _ _ _ _) ?_ (ActiveRun.zero _)⟩
    simp only [cmStep, tm2Prog_active, tm2ProgState, hc4, lt_self_iff_false, ↓reduceIte]
    congr 2; funext r
    by_cases hk : r = stackIdx k
    · subst hk; simp [hcr]
    · by_cases h4 : r = 4
      · subst h4; simp [hk, hc4]
      · simp [hk, h4]
  | succ m ih =>
    intro acc cnt hc4 hcr
    have hne : stackIdx k ≠ 4 := stackIdx_ne4 k
    have hstep1 : cmStep (tm2Prog c) (tm2ActiveState c (.push k f q) hst v .pushRest, cnt) =
        some (tm2ActiveState c (.push k f q) hst v .pushRestInc, Function.update cnt 4 m) := by
      simp [cmStep, tm2Prog_active, tm2ProgState, hc4]
    have hstep2 : cmStep (tm2Prog c)
        (tm2ActiveState c (.push k f q) hst v .pushRestInc, Function.update cnt 4 m) =
        some (tm2ActiveState c (.push k f q) hst v .pushRest,
          Function.update (Function.update cnt 4 m) (stackIdx k) (acc + 1)) := by
      simp [cmStep, tm2Prog_active, tm2ProgState, Function.update_of_ne hne, hcr]
    let cnt' := Function.update (Function.update cnt 4 m) (stackIdx k) (acc + 1)
    have hc4' : cnt' 4 = m := by simp [cnt', Function.update_of_ne hne.symm]
    have hcr' : cnt' (stackIdx k) = acc + 1 := by simp [cnt']
    obtain ⟨s, hs⟩ := ih (acc + 1) cnt' hc4' hcr'
    have hcnt_eq : Function.update (Function.update cnt' 4 0) (stackIdx k) (acc + 1 + m) =
        Function.update (Function.update cnt 4 0) (stackIdx k) (acc + (m + 1)) := by
      funext r
      by_cases hk : r = stackIdx k
      · subst hk; simp [cnt']; omega
      · by_cases h4 : r = 4
        · subst h4; simp [cnt', hk]
        · simp [cnt', hk, h4]
    rw [hcnt_eq] at hs
    exact ⟨s + 2, ActiveRun.step (tm2IsActive_active c _ _ _ _) hstep1
      (ActiveRun.step (tm2IsActive_active c _ _ _ _) hstep2 hs)⟩

lemma divLoop_run_aux (st : RawStmt) (hst : st ∈ suppSt c) (v : Option Γ')
    (k : K') (remPh : Fin 5 → Phase)
    (hdiv : ∀ (j : Fin 5), tm2Prog c (tm2ActiveState c st hst v (.div j)) =
      if hj : j.val < 4 then
        .decBranch (stackIdx k) (tm2ActiveState c st hst v (.div ⟨j.val + 1, by omega⟩))
          (tm2ActiveState c st hst v (remPh j))
      else
        .decBranch (stackIdx k) (tm2ActiveState c st hst v .divInc)
          (tm2ActiveState c st hst v (remPh j)))
    (hdivInc : tm2Prog c (tm2ActiveState c st hst v .divInc) =
      .add 4 1 (tm2ActiveState c st hst v (.div 0))) :
    ∀ (quot acc : ℕ) (d : Fin 5) (cnt : Fin 5 → ℕ),
      cnt (stackIdx k) = 5 * quot + d.val → cnt 4 = acc →
      ∃ steps, ActiveRun (tm2Prog c) (tm2IsActive c) steps
        (tm2ActiveState c st hst v (.div 0), cnt)
        (tm2ActiveState c st hst v (remPh d),
          Function.update (Function.update cnt (stackIdx k) 0) 4 (acc + quot)) := by
  intro quot
  induction quot with
  | zero =>
    intro acc d cnt hcr hc4
    have hstep_dec : ∀ (j : Fin 5) (m : ℕ) (c0 : Fin 5 → ℕ),
        c0 (stackIdx k) = m → (hj : j.val < 4) → 0 < m →
        cmStep (tm2Prog c) (tm2ActiveState c st hst v (.div j), c0) =
          some (tm2ActiveState c st hst v (.div ⟨j.val + 1, by omega⟩),
            Function.update c0 (stackIdx k) (m - 1)) := by
      intro j m c0 hm hj hpos
      simp [cmStep, hdiv j, hj, hm, hpos]
    have hstep_zero : ∀ (j : Fin 5) (c0 : Fin 5 → ℕ),
        c0 (stackIdx k) = 0 →
        cmStep (tm2Prog c) (tm2ActiveState c st hst v (.div j), c0) =
          some (tm2ActiveState c st hst v (remPh j), c0) := by
      intro j c0 h0
      by_cases hj : j.val < 4 <;> simp [cmStep, hdiv j, hj, h0]
    have hfin_eq : ∀ (c0 : Fin 5 → ℕ), c0 = Function.update cnt (stackIdx k) 0 →
        c0 = Function.update (Function.update cnt (stackIdx k) 0) 4 (acc + 0) := by
      intro c0 heq; subst heq; funext r
      by_cases h4 : r = 4
      · subst h4; simp [Function.update_of_ne (stackIdx_ne4 k).symm, hc4]
      · simp [h4]
    have h0 : cnt (stackIdx k) = d.val := by omega
    fin_cases d
    · refine ⟨1, ActiveRun.step (tm2IsActive_active c _ _ _ _) (hstep_zero 0 cnt h0) ?_⟩
      have heq : cnt = Function.update (Function.update cnt (stackIdx k) 0) 4 (acc + 0) := by
        rw [← hfin_eq (Function.update cnt (stackIdx k) 0) rfl]; funext r
        by_cases hk : r = stackIdx k
        · subst hk; simp [h0]
        · simp [hk]
      have hpair : (tm2ActiveState c st hst v (remPh 0), cnt) =
          (tm2ActiveState c st hst v (remPh ((fun i => i) ⟨0, by decide⟩)),
            Function.update (Function.update cnt (stackIdx k) 0) 4 (acc + 0)) :=
        Prod.ext rfl heq
      exact hpair ▸ ActiveRun.zero _
    · have s0 := hstep_dec 0 1 cnt h0 (by decide) (by omega)
      have s1 := hstep_zero 1 (Function.update cnt (stackIdx k) 0) (by simp)
      refine ⟨2, ActiveRun.step (tm2IsActive_active c _ _ _ _) s0
        (ActiveRun.step (tm2IsActive_active c _ _ _ _) s1 ?_)⟩
      rw [← hfin_eq _ rfl]; exact ActiveRun.zero _
    · have s0 := hstep_dec 0 2 cnt h0 (by decide) (by omega)
      have s1 := hstep_dec 1 1 (Function.update cnt (stackIdx k) 1) (by simp) (by decide) (by omega)
      have s2 := hstep_zero 2 (Function.update cnt (stackIdx k) 0) (by simp)
      rw [Function.update_idem] at s1
      refine ⟨3, ActiveRun.step (tm2IsActive_active c _ _ _ _) s0
        (ActiveRun.step (tm2IsActive_active c _ _ _ _) s1
        (ActiveRun.step (tm2IsActive_active c _ _ _ _) s2 ?_))⟩
      rw [← hfin_eq _ rfl]; exact ActiveRun.zero _
    · have s0 := hstep_dec 0 3 cnt h0 (by decide) (by omega)
      have s1 := hstep_dec 1 2 (Function.update cnt (stackIdx k) 2) (by simp) (by decide) (by omega)
      have s2 := hstep_dec 2 1 (Function.update cnt (stackIdx k) 1) (by simp) (by decide) (by omega)
      have s3 := hstep_zero 3 (Function.update cnt (stackIdx k) 0) (by simp)
      rw [Function.update_idem] at s1 s2
      refine ⟨4, ActiveRun.step (tm2IsActive_active c _ _ _ _) s0
        (ActiveRun.step (tm2IsActive_active c _ _ _ _) s1
        (ActiveRun.step (tm2IsActive_active c _ _ _ _) s2
        (ActiveRun.step (tm2IsActive_active c _ _ _ _) s3 ?_)))⟩
      rw [← hfin_eq _ rfl]; exact ActiveRun.zero _
    · have s0 := hstep_dec 0 4 cnt h0 (by decide) (by omega)
      have s1 := hstep_dec 1 3 (Function.update cnt (stackIdx k) 3) (by simp) (by decide) (by omega)
      have s2 := hstep_dec 2 2 (Function.update cnt (stackIdx k) 2) (by simp) (by decide) (by omega)
      have s3 := hstep_dec 3 1 (Function.update cnt (stackIdx k) 1) (by simp) (by decide) (by omega)
      have s4 := hstep_zero 4 (Function.update cnt (stackIdx k) 0) (by simp)
      rw [Function.update_idem] at s1 s2 s3
      refine ⟨5, ActiveRun.step (tm2IsActive_active c _ _ _ _) s0
        (ActiveRun.step (tm2IsActive_active c _ _ _ _) s1
        (ActiveRun.step (tm2IsActive_active c _ _ _ _) s2
        (ActiveRun.step (tm2IsActive_active c _ _ _ _) s3
        (ActiveRun.step (tm2IsActive_active c _ _ _ _) s4 ?_))))⟩
      rw [← hfin_eq _ rfl]; exact ActiveRun.zero _
  | succ m ih =>
    intro acc d cnt hcr hc4
    have hne : stackIdx k ≠ 4 := stackIdx_ne4 k
    set v0 := 5 * m + d.val
    have s0 : cmStep (tm2Prog c) (tm2ActiveState c st hst v (.div 0), cnt) =
        some (tm2ActiveState c st hst v (.div 1), Function.update cnt (stackIdx k) (v0 + 4)) := by
      simp only [cmStep, hdiv 0, show (0 : Fin 5).val < 4 by decide, ↓reduceDIte, hcr]
      rw [if_pos (by omega)]; congr 3; omega
    have s1 : cmStep (tm2Prog c) (tm2ActiveState c st hst v (.div 1), Function.update cnt (stackIdx k) (v0 + 4)) =
        some (tm2ActiveState c st hst v (.div 2), Function.update cnt (stackIdx k) (v0 + 3)) := by
      simp only [cmStep, hdiv 1, show (1 : Fin 5).val < 4 by decide, ↓reduceDIte, Function.update_self]
      rw [if_pos (by omega), Function.update_idem]
      congr 1
    have s2 : cmStep (tm2Prog c) (tm2ActiveState c st hst v (.div 2), Function.update cnt (stackIdx k) (v0 + 3)) =
        some (tm2ActiveState c st hst v (.div 3), Function.update cnt (stackIdx k) (v0 + 2)) := by
      simp only [cmStep, hdiv 2, show (2 : Fin 5).val < 4 by decide, ↓reduceDIte, Function.update_self]
      rw [if_pos (by omega), Function.update_idem]
      congr 1
    have s3 : cmStep (tm2Prog c) (tm2ActiveState c st hst v (.div 3), Function.update cnt (stackIdx k) (v0 + 2)) =
        some (tm2ActiveState c st hst v (.div 4), Function.update cnt (stackIdx k) (v0 + 1)) := by
      simp only [cmStep, hdiv 3, show (3 : Fin 5).val < 4 by decide, ↓reduceDIte, Function.update_self]
      rw [if_pos (by omega), Function.update_idem]
      congr 1
    have s4 : cmStep (tm2Prog c) (tm2ActiveState c st hst v (.div 4), Function.update cnt (stackIdx k) (v0 + 1)) =
        some (tm2ActiveState c st hst v .divInc, Function.update cnt (stackIdx k) v0) := by
      simp only [cmStep, hdiv 4, show ¬ (4 : Fin 5).val < 4 by decide, ↓reduceDIte, Function.update_self]
      rw [if_pos (by omega), Function.update_idem]
      congr 1
    let cnt' := Function.update (Function.update cnt (stackIdx k) v0) 4 (acc + 1)
    have s5 : cmStep (tm2Prog c) (tm2ActiveState c st hst v .divInc, Function.update cnt (stackIdx k) v0) =
        some (tm2ActiveState c st hst v (.div 0), cnt') := by
      simp [cmStep, hdivInc, cnt', Function.update_of_ne hne.symm, hc4]
    have hcr' : cnt' (stackIdx k) = 5 * m + d.val := by simp [cnt', Function.update_of_ne hne, v0]
    have hc4' : cnt' 4 = acc + 1 := by simp [cnt']
    obtain ⟨steps, hrun⟩ := ih (acc + 1) d cnt' hcr' hc4'
    have hcnt_eq : Function.update (Function.update cnt' (stackIdx k) 0) 4 (acc + 1 + m) =
        Function.update (Function.update cnt (stackIdx k) 0) 4 (acc + (m + 1)) := by
      funext r
      by_cases h4 : r = 4
      · subst h4; simp [cnt']; omega
      · by_cases hk : r = stackIdx k
        · subst hk; simp [cnt', h4]
        · simp [cnt', h4, hk]
    rw [hcnt_eq] at hrun
    exact ⟨steps + 6,
      ActiveRun.step (tm2IsActive_active c _ _ _ _) s0
      (ActiveRun.step (tm2IsActive_active c _ _ _ _) s1
      (ActiveRun.step (tm2IsActive_active c _ _ _ _) s2
      (ActiveRun.step (tm2IsActive_active c _ _ _ _) s3
      (ActiveRun.step (tm2IsActive_active c _ _ _ _) s4
      (ActiveRun.step (tm2IsActive_active c _ _ _ _) s5 hrun)))))⟩

lemma popRest_run (k : K') (f : Option Γ' → Option Γ' → Option Γ') (q : RawStmt)
    (hst : Turing.TM2.Stmt.pop k f q ∈ suppSt c) (v : Option Γ') (d : Fin 5)
    (hq : q ∈ suppSt c) :
    ∀ (n acc : ℕ) (cnt : Fin 5 → ℕ), cnt 4 = n → cnt (stackIdx k) = acc →
      ∃ steps, ActiveRun (tm2Prog c) (tm2IsActive c) steps
        (tm2ActiveState c (.pop k f q) hst v (.popRest d), cnt)
        (tm2ActiveState c q hq (f v (ofDigit d)) .run,
          Function.update (Function.update cnt 4 0) (stackIdx k) (acc + n)) := by
  intro n
  induction n with
  | zero =>
    intro acc cnt hc4 hcr
    refine ⟨1, ActiveRun.step (tm2IsActive_active c _ _ _ _) ?_ (ActiveRun.zero _)⟩
    simp only [cmStep, tm2Prog_active, tm2ProgState, hc4, lt_self_iff_false, ↓reduceIte]
    congr 2; funext r
    by_cases hk : r = stackIdx k
    · subst hk; simp [hcr]
    · by_cases h4 : r = 4
      · subst h4; simp [hk, hc4]
      · simp [hk, h4]
  | succ m ih =>
    intro acc cnt hc4 hcr
    have hne : stackIdx k ≠ 4 := stackIdx_ne4 k
    have hstep1 : cmStep (tm2Prog c) (tm2ActiveState c (.pop k f q) hst v (.popRest d), cnt) =
        some (tm2ActiveState c (.pop k f q) hst v (.popRestInc d), Function.update cnt 4 m) := by
      simp [cmStep, tm2Prog_active, tm2ProgState, hc4]
    have hstep2 : cmStep (tm2Prog c)
        (tm2ActiveState c (.pop k f q) hst v (.popRestInc d), Function.update cnt 4 m) =
        some (tm2ActiveState c (.pop k f q) hst v (.popRest d),
          Function.update (Function.update cnt 4 m) (stackIdx k) (acc + 1)) := by
      simp [cmStep, tm2Prog_active, tm2ProgState, Function.update_of_ne hne, hcr]
    let cnt' := Function.update (Function.update cnt 4 m) (stackIdx k) (acc + 1)
    have hc4' : cnt' 4 = m := by simp [cnt', Function.update_of_ne hne.symm]
    have hcr' : cnt' (stackIdx k) = acc + 1 := by simp [cnt']
    obtain ⟨s, hs⟩ := ih (acc + 1) cnt' hc4' hcr'
    have hcnt_eq : Function.update (Function.update cnt' 4 0) (stackIdx k) (acc + 1 + m) =
        Function.update (Function.update cnt 4 0) (stackIdx k) (acc + (m + 1)) := by
      funext r
      by_cases hk : r = stackIdx k
      · subst hk; simp [cnt']; omega
      · by_cases h4 : r = 4
        · subst h4; simp [cnt', hk]
        · simp [cnt', hk, h4]
    rw [hcnt_eq] at hs
    exact ⟨s + 2, ActiveRun.step (tm2IsActive_active c _ _ _ _) hstep1
      (ActiveRun.step (tm2IsActive_active c _ _ _ _) hstep2 hs)⟩

lemma peekRest_run (k : K') (f : Option Γ' → Option Γ' → Option Γ') (q : RawStmt)
    (hst : Turing.TM2.Stmt.peek k f q ∈ suppSt c) (v : Option Γ') (d : Fin 5)
    (hq : q ∈ suppSt c) :
    ∀ (n acc : ℕ) (cnt : Fin 5 → ℕ), cnt 4 = n → cnt (stackIdx k) = acc →
      ∃ steps, ActiveRun (tm2Prog c) (tm2IsActive c) steps
        (tm2ActiveState c (.peek k f q) hst v (.peekRest d), cnt)
        (tm2ActiveState c q hq (f v (ofDigit d)) .run,
          Function.update (Function.update cnt 4 0) (stackIdx k) (acc + 5 * n)) := by
  intro n
  induction n with
  | zero =>
    intro acc cnt hc4 hcr
    refine ⟨1, ActiveRun.step (tm2IsActive_active c _ _ _ _) ?_ (ActiveRun.zero _)⟩
    simp only [cmStep, tm2Prog_active, tm2ProgState, hc4, lt_self_iff_false, ↓reduceIte]
    congr 2; funext r
    by_cases hk : r = stackIdx k
    · subst hk; simp [hcr]
    · by_cases h4 : r = 4
      · subst h4; simp [hk, hc4]
      · simp [hk, h4]
  | succ m ih =>
    intro acc cnt hc4 hcr
    have hne : stackIdx k ≠ 4 := stackIdx_ne4 k
    have hstep1 : cmStep (tm2Prog c) (tm2ActiveState c (.peek k f q) hst v (.peekRest d), cnt) =
        some (tm2ActiveState c (.peek k f q) hst v (.peekRestInc d), Function.update cnt 4 m) := by
      simp [cmStep, tm2Prog_active, tm2ProgState, hc4]
    have hstep2 : cmStep (tm2Prog c)
        (tm2ActiveState c (.peek k f q) hst v (.peekRestInc d), Function.update cnt 4 m) =
        some (tm2ActiveState c (.peek k f q) hst v (.peekRest d),
          Function.update (Function.update cnt 4 m) (stackIdx k) (acc + 5)) := by
      simp [cmStep, tm2Prog_active, tm2ProgState, Function.update_of_ne hne, hcr]
    let cnt' := Function.update (Function.update cnt 4 m) (stackIdx k) (acc + 5)
    have hc4' : cnt' 4 = m := by simp [cnt', Function.update_of_ne hne.symm]
    have hcr' : cnt' (stackIdx k) = acc + 5 := by simp [cnt']
    obtain ⟨s, hs⟩ := ih (acc + 5) cnt' hc4' hcr'
    have hcnt_eq : Function.update (Function.update cnt' 4 0) (stackIdx k) (acc + 5 + 5 * m) =
        Function.update (Function.update cnt 4 0) (stackIdx k) (acc + 5 * (m + 1)) := by
      funext r
      by_cases hk : r = stackIdx k
      · subst hk; simp [cnt']; omega
      · by_cases h4 : r = 4
        · subst h4; simp [cnt', hk]
        · simp [cnt', hk, h4]
    rw [hcnt_eq] at hs
    exact ⟨s + 2, ActiveRun.step (tm2IsActive_active c _ _ _ _) hstep1
      (ActiveRun.step (tm2IsActive_active c _ _ _ _) hstep2 hs)⟩

/-- Embed a `TM2` configuration (whose label, if `some`, lies in `suppL c`) into the 5-counter machine! -/
def CfgInSupp (cfg : RawCfg) : Prop :=
  ∀ l, cfg.l = some l → l ∈ suppL c

noncomputable def embedTM2Cfg (cfg : RawCfg) (h : CfgInSupp c cfg) : CMCfg (tm2Card c) :=
  match hl : cfg.l with
  | none => (tm2HaltedState c cfg.var, encStacks cfg.stk)
  | some l => (tm2ActiveState c (tr l) (tr_mem_suppSt c (h l hl)) cfg.var .run, encStacks cfg.stk)

lemma embedTM2Cfg_none (v : Option Γ') (stk : K' → List Γ') (h : CfgInSupp c ⟨none, v, stk⟩) :
    embedTM2Cfg c ⟨none, v, stk⟩ h = (tm2HaltedState c v, encStacks stk) := rfl

lemma embedTM2Cfg_some (l : Λ') (v : Option Γ') (stk : K' → List Γ') (hl : l ∈ suppL c)
    (h : CfgInSupp c ⟨some l, v, stk⟩) :
    embedTM2Cfg c ⟨some l, v, stk⟩ h =
      (tm2ActiveState c (tr l) (tr_mem_suppSt c hl) v .run, encStacks stk) := rfl

lemma stepAux_inSupp :
    ∀ (st : RawStmt) (_hst : st ∈ suppSt c) (v : Option Γ') (stk : K' → List Γ'),
      CfgInSupp c (Turing.TM2.stepAux st v stk) := by
  intro st
  induction st with
  | push k f q ih =>
    intro hst v stk
    exact ih (suppSt_closed c hst (by simp [Turing.TM2.stmts₁, tm2_self_mem_stmts₁])) v _
  | peek k f q ih =>
    intro hst v stk
    exact ih (suppSt_closed c hst (by simp [Turing.TM2.stmts₁, tm2_self_mem_stmts₁])) _ stk
  | pop k f q ih =>
    intro hst v stk
    exact ih (suppSt_closed c hst (by simp [Turing.TM2.stmts₁, tm2_self_mem_stmts₁])) _ _
  | load a q ih =>
    intro hst v stk
    exact ih (suppSt_closed c hst (by simp [Turing.TM2.stmts₁, tm2_self_mem_stmts₁])) _ stk
  | branch f q₁ q₂ ih₁ ih₂ =>
    intro hst v stk
    cases hf : f v
    · simp only [Turing.TM2.stepAux, hf, Bool.cond_false]
      exact ih₂ (suppSt_closed c hst (by simp [Turing.TM2.stmts₁, tm2_self_mem_stmts₁])) v stk
    · simp only [Turing.TM2.stepAux, hf, Bool.cond_true]
      exact ih₁ (suppSt_closed c hst (by simp [Turing.TM2.stmts₁, tm2_self_mem_stmts₁])) v stk
  | goto f =>
    intro hst v stk l hl
    simp only [Turing.TM2.stepAux, Option.some.injEq] at hl
    subst hl
    exact suppSt_supports c hst v
  | halt =>
    intro _ _ _ l hl
    simp [Turing.TM2.stepAux] at hl

/-- Main 1-statement simulation: executing `st` takes `≥ 1` strictly active steps to `embedTM2Cfg (stepAux st v stk)`! -/
lemma stepAux_activeRun :
    ∀ (st : RawStmt) (hst : st ∈ suppSt c) (v : Option Γ') (stk : K' → List Γ'),
      ∃ steps, 0 < steps ∧
        ActiveRun (tm2Prog c) (tm2IsActive c) steps
          (tm2ActiveState c st hst v .run, encStacks stk)
          (embedTM2Cfg c (Turing.TM2.stepAux st v stk) (stepAux_inSupp c st hst v stk)) := by
  intro st
  induction st with
  | load a q ih =>
    intro hst v stk
    have hq : q ∈ suppSt c := suppSt_closed c hst (by simp [Turing.TM2.stmts₁, tm2_self_mem_stmts₁])
    have hs1 : cmStep (tm2Prog c) (tm2ActiveState c (.load a q) hst v .run, encStacks stk) =
        some (tm2ActiveState c q hq (a v) .run, encStacks stk) := by
      simp [cmStep, tm2Prog_active, tm2ProgState]
    obtain ⟨n, _, hn⟩ := ih hq (a v) stk
    exact ⟨n + 1, Nat.succ_pos n, ActiveRun.step (tm2IsActive_active c _ _ _ _) hs1 hn⟩
  | branch f q₁ q₂ ih₁ ih₂ =>
    intro hst v stk
    cases hf : f v
    · have hq : q₂ ∈ suppSt c := suppSt_closed c hst (by simp [Turing.TM2.stmts₁, tm2_self_mem_stmts₁])
      have hs1 : cmStep (tm2Prog c) (tm2ActiveState c (.branch f q₁ q₂) hst v .run, encStacks stk) =
          some (tm2ActiveState c q₂ hq v .run, encStacks stk) := by
        simp [cmStep, tm2Prog_active, tm2ProgState, hf]
      obtain ⟨n, _, hn⟩ := ih₂ hq v stk
      refine ⟨n + 1, Nat.succ_pos n, ActiveRun.step (tm2IsActive_active c _ _ _ _) hs1 ?_⟩
      simpa only [Turing.TM2.stepAux, hf, Bool.cond_false] using hn
    · have hq : q₁ ∈ suppSt c := suppSt_closed c hst (by simp [Turing.TM2.stmts₁, tm2_self_mem_stmts₁])
      have hs1 : cmStep (tm2Prog c) (tm2ActiveState c (.branch f q₁ q₂) hst v .run, encStacks stk) =
          some (tm2ActiveState c q₁ hq v .run, encStacks stk) := by
        simp [cmStep, tm2Prog_active, tm2ProgState, hf]
      obtain ⟨n, _, hn⟩ := ih₁ hq v stk
      refine ⟨n + 1, Nat.succ_pos n, ActiveRun.step (tm2IsActive_active c _ _ _ _) hs1 ?_⟩
      simpa only [Turing.TM2.stepAux, hf, Bool.cond_true] using hn
  | goto f =>
    intro hst v stk
    have hf : f v ∈ suppL c := suppSt_supports c hst v
    have hs1 : cmStep (tm2Prog c) (tm2ActiveState c (.goto f) hst v .run, encStacks stk) =
        some (tm2ActiveState c (tr (f v)) (tr_mem_suppSt c hf) v .run, encStacks stk) := by
      simp [cmStep, tm2Prog_active, tm2ProgState]
    exact ⟨1, Nat.zero_lt_one, ActiveRun.step (tm2IsActive_active c _ _ _ _) hs1 (ActiveRun.zero _)⟩
  | halt =>
    intro hst v stk
    have hs1 : cmStep (tm2Prog c) (tm2ActiveState c .halt hst v .run, encStacks stk) =
        some (tm2HaltedState c v, encStacks stk) := by
      simp [cmStep, tm2Prog_active, tm2ProgState]
    exact ⟨1, Nat.zero_lt_one, ActiveRun.step (tm2IsActive_active c _ _ _ _) hs1 (ActiveRun.zero _)⟩
  | push k f q ih =>
    intro hst v stk
    have hq : q ∈ suppSt c := suppSt_closed c hst (by simp [Turing.TM2.stmts₁, tm2_self_mem_stmts₁])
    have hs0 : cmStep (tm2Prog c) (tm2ActiveState c (.push k f q) hst v .run, encStacks stk) =
        some (tm2ActiveState c (.push k f q) hst v .pushLoop, encStacks stk) := by
      simp [cmStep, tm2Prog_active, tm2ProgState]
    obtain ⟨s1, hr1⟩ := pushLoop_run c k f q hst v (encStack (stk k)) 0 (encStacks stk)
      (encStacks_apply stk k) (encStacks_four stk)
    let cnt1 := Function.update (Function.update (encStacks stk) (stackIdx k) 0) 4 (0 + 5 * encStack (stk k))
    let cnt2 := Function.update (Function.update (encStacks stk) (stackIdx k) 0) 4
      (5 * encStack (stk k) + gammaDigit (f v))
    have hs2 : cmStep (tm2Prog c) (tm2ActiveState c (.push k f q) hst v .pushAdd, cnt1) =
        some (tm2ActiveState c (.push k f q) hst v .pushRest, cnt2) := by
      simp only [cmStep, tm2Prog_active, tm2ProgState, cnt1, cnt2, Function.update_self, zero_add,
        Function.update_idem]
    obtain ⟨s3, hr3⟩ := pushRest_run c k f q hst v hq
      (5 * encStack (stk k) + gammaDigit (f v)) 0 cnt2 (by simp [cnt2])
      (by simp [cnt2, Function.update_of_ne (stackIdx_ne4 k)])
    have hcnt_final : Function.update (Function.update cnt2 4 0) (stackIdx k)
        (0 + (5 * encStack (stk k) + gammaDigit (f v))) =
        encStacks (Function.update stk k (f v :: stk k)) := by
      rw [← encStacks_update, encStack]
      funext r
      by_cases hk : r = stackIdx k
      · subst hk; simp [cnt2]
      · by_cases h4 : r = 4
        · subst h4; simp [cnt2, hk, encStacks_four]
        · simp [cnt2, hk, h4]
    rw [hcnt_final] at hr3
    obtain ⟨s4, _, hr4⟩ := ih hq v (Function.update stk k (f v :: stk k))
    exact ⟨s1 + (s3 + s4 + 1) + 1, by omega,
      ActiveRun.step (tm2IsActive_active c _ _ _ _) hs0
        (hr1.trans (ActiveRun.step (tm2IsActive_active c _ _ _ _) hs2 (hr3.trans hr4)))⟩
  | pop k f q ih =>
    intro hst v stk
    have hq : q ∈ suppSt c := suppSt_closed c hst (by simp [Turing.TM2.stmts₁, tm2_self_mem_stmts₁])
    have hs0 : cmStep (tm2Prog c) (tm2ActiveState c (.pop k f q) hst v .run, encStacks stk) =
        some (tm2ActiveState c (.pop k f q) hst v (.div 0), encStacks stk) := by
      simp [cmStep, tm2Prog_active, tm2ProgState]
    have hdiv : ∀ (j : Fin 5), tm2Prog c (tm2ActiveState c (.pop k f q) hst v (.div j)) =
        if hj : j.val < 4 then
          .decBranch (stackIdx k) (tm2ActiveState c (.pop k f q) hst v (.div ⟨j.val + 1, by omega⟩))
            (tm2ActiveState c (.pop k f q) hst v (.popRest j))
        else
          .decBranch (stackIdx k) (tm2ActiveState c (.pop k f q) hst v .divInc)
            (tm2ActiveState c (.pop k f q) hst v (.popRest j)) := fun j => by
      simp [tm2Prog_active, tm2ProgState]
    have hdivInc : tm2Prog c (tm2ActiveState c (.pop k f q) hst v .divInc) =
        .add 4 1 (tm2ActiveState c (.pop k f q) hst v (.div 0)) := by
      simp [tm2Prog_active, tm2ProgState]
    cases hstk : stk k with
    | nil =>
      have hcr : encStacks stk (stackIdx k) = 5 * 0 + (0 : Fin 5).val := by
        rw [encStacks_apply, hstk]; rfl
      obtain ⟨s1, hr1⟩ := divLoop_run_aux c (.pop k f q) hst v k Phase.popRest hdiv hdivInc
        0 0 0 (encStacks stk) hcr (encStacks_four stk)
      let cnt1 := Function.update (Function.update (encStacks stk) (stackIdx k) 0) 4 (0 + 0)
      obtain ⟨s2, hr2⟩ := popRest_run c k f q hst v 0 hq 0 0 cnt1
        (by simp [cnt1]) (by simp [cnt1, Function.update_of_ne (stackIdx_ne4 k)])
      have hcnt_final : Function.update (Function.update cnt1 4 0) (stackIdx k) (0 + 0) =
          encStacks (Function.update stk k (stk k).tail) := by
        rw [hstk, List.tail_nil, ← encStacks_update]
        funext r
        by_cases hk : r = stackIdx k
        · subst hk; simp [cnt1, encStack]
        · by_cases h4 : r = 4
          · subst h4; simp [cnt1, hk, encStacks_four]
          · simp [cnt1, hk, h4]
      rw [hcnt_final] at hr2
      obtain ⟨s3, _, hr3⟩ := ih hq (f v none) (Function.update stk k (stk k).tail)
      have hgoal : Turing.TM2.stepAux (.pop k f q) v stk =
          Turing.TM2.stepAux q (f v none) (Function.update stk k (stk k).tail) := by
        simp [Turing.TM2.stepAux, hstk]
      refine ⟨s1 + (s2 + s3) + 1, by omega, ?_⟩
      simpa only [hgoal] using
        ActiveRun.step (tm2IsActive_active c _ _ _ _) hs0 (hr1.trans (hr2.trans hr3))
    | cons x xs =>
      have hcr : encStacks stk (stackIdx k) = 5 * encStack xs + (gammaDigitFin x).val := by
        rw [encStacks_apply, hstk, encStack, gammaDigitFin_val]
      obtain ⟨s1, hr1⟩ := divLoop_run_aux c (.pop k f q) hst v k Phase.popRest hdiv hdivInc
        (encStack xs) 0 (gammaDigitFin x) (encStacks stk) hcr (encStacks_four stk)
      let cnt1 := Function.update (Function.update (encStacks stk) (stackIdx k) 0) 4 (0 + encStack xs)
      obtain ⟨s2, hr2⟩ := popRest_run c k f q hst v (gammaDigitFin x) hq (encStack xs) 0 cnt1
        (by simp [cnt1]) (by simp [cnt1, Function.update_of_ne (stackIdx_ne4 k)])
      rw [ofDigit_gammaDigitFin] at hr2
      have hcnt_final : Function.update (Function.update cnt1 4 0) (stackIdx k) (0 + encStack xs) =
          encStacks (Function.update stk k (stk k).tail) := by
        rw [hstk, List.tail_cons, ← encStacks_update]
        funext r
        by_cases hk : r = stackIdx k
        · subst hk; simp [cnt1]
        · by_cases h4 : r = 4
          · subst h4; simp [cnt1, hk, encStacks_four]
          · simp [cnt1, hk, h4]
      rw [hcnt_final] at hr2
      obtain ⟨s3, _, hr3⟩ := ih hq (f v (some x)) (Function.update stk k (stk k).tail)
      have hgoal : Turing.TM2.stepAux (.pop k f q) v stk =
          Turing.TM2.stepAux q (f v (some x)) (Function.update stk k (stk k).tail) := by
        simp [Turing.TM2.stepAux, hstk]
      refine ⟨s1 + (s2 + s3) + 1, by omega, ?_⟩
      simpa only [hgoal] using
        ActiveRun.step (tm2IsActive_active c _ _ _ _) hs0 (hr1.trans (hr2.trans hr3))
  | peek k f q ih =>
    intro hst v stk
    have hq : q ∈ suppSt c := suppSt_closed c hst (by simp [Turing.TM2.stmts₁, tm2_self_mem_stmts₁])
    have hs0 : cmStep (tm2Prog c) (tm2ActiveState c (.peek k f q) hst v .run, encStacks stk) =
        some (tm2ActiveState c (.peek k f q) hst v (.div 0), encStacks stk) := by
      simp [cmStep, tm2Prog_active, tm2ProgState]
    have hdiv : ∀ (j : Fin 5), tm2Prog c (tm2ActiveState c (.peek k f q) hst v (.div j)) =
        if hj : j.val < 4 then
          .decBranch (stackIdx k) (tm2ActiveState c (.peek k f q) hst v (.div ⟨j.val + 1, by omega⟩))
            (tm2ActiveState c (.peek k f q) hst v (.peekAdd j))
        else
          .decBranch (stackIdx k) (tm2ActiveState c (.peek k f q) hst v .divInc)
            (tm2ActiveState c (.peek k f q) hst v (.peekAdd j)) := fun j => by
      simp [tm2Prog_active, tm2ProgState]
    have hdivInc : tm2Prog c (tm2ActiveState c (.peek k f q) hst v .divInc) =
        .add 4 1 (tm2ActiveState c (.peek k f q) hst v (.div 0)) := by
      simp [tm2Prog_active, tm2ProgState]
    cases hstk : stk k with
    | nil =>
      have hcr : encStacks stk (stackIdx k) = 5 * 0 + (0 : Fin 5).val := by
        rw [encStacks_apply, hstk]; rfl
      obtain ⟨s1, hr1⟩ := divLoop_run_aux c (.peek k f q) hst v k Phase.peekAdd hdiv hdivInc
        0 0 0 (encStacks stk) hcr (encStacks_four stk)
      let cnt1 := Function.update (Function.update (encStacks stk) (stackIdx k) 0) 4 (0 + 0)
      let cnt2 := Function.update cnt1 (stackIdx k) 0
      have hs2 : cmStep (tm2Prog c) (tm2ActiveState c (.peek k f q) hst v (.peekAdd 0), cnt1) =
          some (tm2ActiveState c (.peek k f q) hst v (.peekRest 0), cnt2) := by
        simp [cmStep, tm2Prog_active, tm2ProgState, cnt1, cnt2, Function.update_of_ne (stackIdx_ne4 k)]
      obtain ⟨s3, hr3⟩ := peekRest_run c k f q hst v 0 hq 0 0 cnt2
        (by simp [cnt2, cnt1, Function.update_of_ne (stackIdx_ne4 k).symm]) (by simp [cnt2])
      have hcnt_final : Function.update (Function.update cnt2 4 0) (stackIdx k) (0 + 5 * 0) =
          encStacks stk := by
        funext r
        by_cases hk : r = stackIdx k
        · subst hk; rw [encStacks_apply, hstk]; simp [encStack]
        · by_cases h4 : r = 4
          · subst h4; simp [hk, encStacks_four]
          · simp [cnt2, cnt1, hk, h4]
      rw [hcnt_final] at hr3
      obtain ⟨s4, _, hr4⟩ := ih hq (f v none) stk
      have hgoal : Turing.TM2.stepAux (.peek k f q) v stk = Turing.TM2.stepAux q (f v none) stk := by
        simp [Turing.TM2.stepAux, hstk]
      refine ⟨s1 + (s3 + s4 + 1) + 1, by omega, ?_⟩
      simpa only [hgoal] using
        ActiveRun.step (tm2IsActive_active c _ _ _ _) hs0
          (hr1.trans (ActiveRun.step (tm2IsActive_active c _ _ _ _) hs2 (hr3.trans hr4)))
    | cons x xs =>
      have hcr : encStacks stk (stackIdx k) = 5 * encStack xs + (gammaDigitFin x).val := by
        rw [encStacks_apply, hstk, encStack, gammaDigitFin_val]
      obtain ⟨s1, hr1⟩ := divLoop_run_aux c (.peek k f q) hst v k Phase.peekAdd hdiv hdivInc
        (encStack xs) 0 (gammaDigitFin x) (encStacks stk) hcr (encStacks_four stk)
      let cnt1 := Function.update (Function.update (encStacks stk) (stackIdx k) 0) 4 (0 + encStack xs)
      let cnt2 := Function.update cnt1 (stackIdx k) (gammaDigitFin x).val
      have hs2 : cmStep (tm2Prog c) (tm2ActiveState c (.peek k f q) hst v (.peekAdd (gammaDigitFin x)), cnt1) =
          some (tm2ActiveState c (.peek k f q) hst v (.peekRest (gammaDigitFin x)), cnt2) := by
        simp [cmStep, tm2Prog_active, tm2ProgState, cnt1, cnt2, Function.update_of_ne (stackIdx_ne4 k)]
      obtain ⟨s3, hr3⟩ := peekRest_run c k f q hst v (gammaDigitFin x) hq (encStack xs)
        (gammaDigitFin x).val cnt2
        (by simp [cnt2, cnt1, Function.update_of_ne (stackIdx_ne4 k).symm]) (by simp [cnt2])
      rw [ofDigit_gammaDigitFin] at hr3
      have hcnt_final : Function.update (Function.update cnt2 4 0) (stackIdx k)
          ((gammaDigitFin x).val + 5 * encStack xs) = encStacks stk := by
        funext r
        by_cases hk : r = stackIdx k
        · subst hk; rw [encStacks_apply, hstk, encStack, gammaDigitFin_val]; simp; omega
        · by_cases h4 : r = 4
          · subst h4; simp [hk, encStacks_four]
          · simp [cnt2, cnt1, hk, h4]
      rw [hcnt_final] at hr3
      obtain ⟨s4, _, hr4⟩ := ih hq (f v (some x)) stk
      have hgoal : Turing.TM2.stepAux (.peek k f q) v stk =
          Turing.TM2.stepAux q (f v (some x)) stk := by
        simp [Turing.TM2.stepAux, hstk]
      refine ⟨s1 + (s3 + s4 + 1) + 1, by omega, ?_⟩
      simpa only [hgoal] using
        ActiveRun.step (tm2IsActive_active c _ _ _ _) hs0
          (hr1.trans (ActiveRun.step (tm2IsActive_active c _ _ _ _) hs2 (hr3.trans hr4)))

/-- Exact reachability equivalence between `PartrecToTM2.tr` and the compiled 5-counter machine! -/
theorem tm2_reaches_iff_cm_reaches (a : RawCfg) (ha : CfgInSupp c a) (v : List ℕ) :
    StateTransition.Reaches (Turing.TM2.step (tr : Λ' → RawStmt)) a (halt v : RawCfg) ↔
      StateTransition.Reaches (cmStep (tm2Prog c)) (embedTM2Cfg c a ha)
        (embedTM2Cfg c (halt v : RawCfg) (by intro l hl; cases hl)) := by
  have hhalt_supp : CfgInSupp c (halt v : RawCfg) := by intro l hl; cases hl
  constructor
  · intro h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact Relation.ReflTransGen.refl
    | @head x y hxy _ ih =>
      rcases x with ⟨_ | l, vx, stkx⟩
      · simp [Turing.TM2.step] at hxy
      · simp only [Turing.TM2.step, Option.mem_def, Option.some.injEq] at hxy
        subst hxy
        have hl : l ∈ suppL c := ha l rfl
        have hy_supp : CfgInSupp c (Turing.TM2.stepAux (tr l : RawStmt) vx stkx) :=
          stepAux_inSupp c (tr l) (tr_mem_suppSt c hl) vx stkx
        obtain ⟨_, _, hrun⟩ := stepAux_activeRun c (tr l) (tr_mem_suppSt c hl) vx stkx
        exact hrun.toReaches.trans (ih hy_supp)
  · intro h
    rw [reaches_iff_exists_cmRunIn] at h
    obtain ⟨N, hN⟩ := h
    induction N using Nat.strong_induction_on generalizing a with
    | h N ih =>
      rcases a with ⟨_ | l, va, stka⟩
      · generalize hx : embedTM2Cfg c ⟨none, va, stka⟩ ha = x at hN
        cases hN with
        | zero =>
          have hfst := congrArg Prod.fst hx
          have hsnd := congrArg Prod.snd hx
          dsimp only [embedTM2Cfg, halt] at hfst hsnd
          have hva : va = none := by
            have := (tm2Equiv c).injective hfst
            cases this; rfl
          have hstk : stka = K'.elim (trList v) [] [] [] := encStacks_injective hsnd
          subst hva hstk
          exact Relation.ReflTransGen.refl
        | step hs _ =>
          rw [← hx] at hs
          simp [embedTM2Cfg, cmStep, tm2Prog_halted] at hs
      · have hl : l ∈ suppL c := ha l rfl
        let a' : RawCfg := Turing.TM2.stepAux (tr l : RawStmt) va stka
        have ha' : CfgInSupp c a' := stepAux_inSupp c (tr l) (tr_mem_suppSt c hl) va stka
        obtain ⟨k, hkpos, hact⟩ := stepAux_activeRun c (tr l) (tr_mem_suppSt c hl) va stka
        obtain ⟨hle, hrem⟩ := activeRun_cancel hact hN (tm2IsActive_halted c none)
        have hlt : N - k < N := Nat.sub_lt (by omega) hkpos
        have htail := ih (N - k) hlt a' ha' hrem
        have hstep1 : a' ∈ Turing.TM2.step (tr : Λ' → RawStmt) ⟨some l, va, stka⟩ := by
          simp [Turing.TM2.step, a']
        exact Relation.ReflTransGen.head hstep1 htail

end TM2Compile

/-! ### Part 3D: Undecidable `TM2` Instance & Computability of `m ↦ encCM (initCM m)` -/

theorem exists_undecidable_tm2 :
    ∃ c : Turing.ToPartrec.Code,
      ¬ ComputablePred (fun n : ℕ =>
        StateTransition.Reaches (Turing.TM2.step (Turing.PartrecToTM2.tr : Turing.PartrecToTM2.Λ' → RawStmt))
          (Turing.PartrecToTM2.init c [n]) (Turing.PartrecToTM2.halt [0])) := by
  let f : ℕ →. ℕ := fun n => ((Denumerable.ofNat Nat.Partrec.Code n).eval 0).map (fun _ => 0)
  have hf : Partrec f :=
    (Nat.Partrec.Code.eval_part.comp (Computable.ofNat _) (Computable.const 0)).map
      (Computable.const 0).to₂
  obtain ⟨c, hc⟩ := Turing.ToPartrec.Code.exists_code (Nat.Partrec'.part_iff₁.mpr hf)
  refine ⟨c, fun h => ComputablePred.halting_problem 0 ?_⟩
  classical
  have ht : ComputablePred (fun a : Nat.Partrec.Code =>
      StateTransition.Reaches (Turing.TM2.step (Turing.PartrecToTM2.tr : Turing.PartrecToTM2.Λ' → RawStmt))
        (Turing.PartrecToTM2.init c [Encodable.encode a]) (Turing.PartrecToTM2.halt [0])) :=
    Computable.computablePred (h.decide.comp Computable.encode)
  refine ht.of_eq fun a => ?_
  have hr := hc (⟨[Encodable.encode a], rfl⟩ : List.Vector ℕ 1)
  change c.eval [Encodable.encode a] = (fun n => [n]) <$> f (Encodable.encode a) at hr
  have he : (Turing.PartrecToTM2.halt [0] : RawCfg) ∈
      StateTransition.eval (Turing.TM2.step (Turing.PartrecToTM2.tr : Turing.PartrecToTM2.Λ' → RawStmt))
        (Turing.PartrecToTM2.init c [Encodable.encode a]) ↔
      StateTransition.Reaches (Turing.TM2.step (Turing.PartrecToTM2.tr : Turing.PartrecToTM2.Λ' → RawStmt))
        (Turing.PartrecToTM2.init c [Encodable.encode a]) (Turing.PartrecToTM2.halt [0]) :=
    StateTransition.mem_eval.trans (and_iff_left (by rfl))
  rw [← he, Turing.PartrecToTM2.tr_eval, hr]
  change Turing.PartrecToTM2.halt [0] ∈
      Part.map Turing.PartrecToTM2.halt (Part.map (fun n => [n]) (f (Encodable.encode a))) ↔ _
  simp only [Part.mem_map_iff, f, Denumerable.ofNat_encode, Part.dom_iff_mem]
  aesop

/-- Closed-form computable recurrence for `encStack (trList [m])`! -/
def trListEnc : ℕ → ℕ
  | 0 => 2
  | m + 1 => 5 * trListEnc ((m + 1) / 2) + if (m + 1) % 2 = 0 then 3 else 4

lemma trListEnc_pos (m : ℕ) (hm : 0 < m) :
    trListEnc m = 5 * trListEnc (m / 2) + if m % 2 = 0 then 3 else 4 := by
  cases m with
  | zero => omega
  | succ k => rw [trListEnc]

lemma trListEnc_posNum : ∀ p : PosNum,
    trListEnc (p : ℕ) = encStack (Turing.PartrecToTM2.trPosNum p ++ [Turing.PartrecToTM2.Γ'.cons]) := by
  intro p
  induction p with
  | one =>
    change trListEnc 1 = encStack [Turing.PartrecToTM2.Γ'.bit1, Turing.PartrecToTM2.Γ'.cons]
    rw [trListEnc]; simp [trListEnc, encStack, gammaDigit]
  | bit0 q ih =>
    have hq : 0 < (q : ℕ) := PosNum.cast_pos q
    have hcast : ((PosNum.bit0 q : PosNum) : ℕ) = 2 * (q : ℕ) := by
      simp [two_mul]
    rw [hcast, trListEnc_pos (2 * (q : ℕ)) (by omega)]
    have hdiv : 2 * (q : ℕ) / 2 = (q : ℕ) := by omega
    have hmod : 2 * (q : ℕ) % 2 = 0 := by omega
    rw [hdiv, hmod, if_pos rfl, ih]
    rfl
  | bit1 q ih =>
    have hcast : ((PosNum.bit1 q : PosNum) : ℕ) = 2 * (q : ℕ) + 1 := by
      simp [two_mul]
    rw [hcast, trListEnc_pos (2 * (q : ℕ) + 1) (by omega)]
    have hdiv : (2 * (q : ℕ) + 1) / 2 = (q : ℕ) := by omega
    have hmod : (2 * (q : ℕ) + 1) % 2 = 1 := by omega
    rw [hdiv, hmod, if_neg (by omega), ih]
    rfl

lemma trListEnc_eq (m : ℕ) :
    trListEnc m = encStack (Turing.PartrecToTM2.trList [m]) := by
  simp only [Turing.PartrecToTM2.trList, Turing.PartrecToTM2.trNat]
  have hcast : (((m : Num) : ℕ)) = m := by simp
  cases h : (m : Num) with
  | zero =>
    have hm : m = 0 := by rw [h] at hcast; simpa using hcast.symm
    subst hm; rw [trListEnc]; rfl
  | pos p =>
    have hm : m = (p : ℕ) := by rw [h] at hcast; simpa using hcast.symm
    rw [hm]; exact trListEnc_posNum p

def natIsZero : ℕ → Bool
  | 0 => true
  | _ + 1 => false

lemma computable_iterate {α σ : Type*} [Primcodable α] [Primcodable σ]
    {n : α → ℕ} {init : α → σ} {step : σ → σ}
    (hn : Computable n) (hinit : Computable init) (hstep : Computable step) :
    Computable (fun a => step^[n a] (init a)) := by
  let F : α → ℕ → Part σ := fun a k =>
    @Nat.rec (fun _ => Part σ) (Part.some (init a))
      (fun _ ih => ih.bind fun b => Part.some (step b)) k
  have hrec : Partrec (fun a => F a (n a)) :=
    Partrec.nat_rec hn hinit.partrec ((hstep.comp Computable.snd).partrec.comp Computable.snd).to₂
  exact Partrec.of_eq_tot hrec fun a => by
    suffices ∀ k : ℕ, step^[k] (init a) ∈ F a k from this (n a)
    intro k
    induction k with
    | zero => exact Part.mem_some _
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact Part.mem_bind_iff.mpr ⟨step^[m] (init a), ih, Part.mem_some _⟩

lemma computable_natIsZero : Computable natIsZero := by
  have h : Computable (fun n : ℕ => (fun _ : Bool => false)^[n] true) :=
    computable_iterate Computable.id (Computable.const true) (Computable.const false)
  exact h.of_eq fun n => by
    cases n with
    | zero => rfl
    | succ k => simp [Function.iterate_succ_apply', natIsZero]

lemma computable_trListEnc : Computable trListEnc := by
  let step1 : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ := fun s =>
    cond (natIsZero s.1) s
      (s.1 / 2, 5 * s.2.1, s.2.2 + s.2.1 * cond (natIsZero (s.1 % 2)) 3 4)
  have hstep1 : Computable step1 := by
    have h0 : Computable (fun s : ℕ × ℕ × ℕ => s.1) := Computable.fst
    have h1 : Computable (fun s : ℕ × ℕ × ℕ => s.2.1) := Computable.fst.comp Computable.snd
    have h2 : Computable (fun s : ℕ × ℕ × ℕ => s.2.2) := Computable.snd.comp Computable.snd
    have hdiv : Computable (fun s : ℕ × ℕ × ℕ => s.1 / 2) :=
      Primrec.nat_div.to_comp.comp h0 (Computable.const 2)
    have hmod : Computable (fun s : ℕ × ℕ × ℕ => s.1 % 2) :=
      Primrec.nat_mod.to_comp.comp h0 (Computable.const 2)
    have hdig : Computable (fun s : ℕ × ℕ × ℕ => cond (natIsZero (s.1 % 2)) 3 4) :=
      Computable.cond (computable_natIsZero.comp hmod) (Computable.const 3) (Computable.const 4)
    have hmul5 : Computable (fun s : ℕ × ℕ × ℕ => 5 * s.2.1) :=
      Primrec.nat_mul.to_comp.comp (Computable.const 5) h1
    have hacc2 : Computable (fun s : ℕ × ℕ × ℕ => s.2.2 + s.2.1 * cond (natIsZero (s.1 % 2)) 3 4) :=
      Primrec.nat_add.to_comp.comp h2 (Primrec.nat_mul.to_comp.comp h1 hdig)
    exact Computable.cond (computable_natIsZero.comp h0) Computable.id
      (hdiv.pair (hmul5.pair hacc2))
  have hiter : Computable (fun m : ℕ => step1^[m] (m, 1, 0)) :=
    computable_iterate Computable.id
      (Computable.id.pair ((Computable.const 1).pair (Computable.const 0))) hstep1
  have hout : Computable (fun s : ℕ × ℕ × ℕ => s.2.2 + s.2.1 * 2) :=
    Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.snd)
      (Primrec.nat_mul.to_comp.comp (Computable.fst.comp Computable.snd) (Computable.const 2))
  have hinv : ∀ (steps m mult acc : ℕ), m < 2 ^ steps →
      let r := step1^[steps] (m, mult, acc)
      r.2.2 + r.2.1 * 2 = acc + mult * trListEnc m := by
    intro steps
    induction steps with
    | zero =>
      intro m mult acc hm
      have hm0 : m = 0 := by omega
      subst hm0; simp [trListEnc]
    | succ s ih =>
      intro m mult acc hm
      rw [Function.iterate_succ_apply]
      cases m with
      | zero =>
        have hs : step1 (0, mult, acc) = (0, mult, acc) := rfl
        rw [hs]
        have h0 := ih 0 mult acc (by positivity)
        simpa [trListEnc] using h0
      | succ k =>
        have hstep_eq : step1 (k + 1, mult, acc) =
            ((k + 1) / 2, 5 * mult, acc + mult * cond (natIsZero ((k + 1) % 2)) 3 4) := rfl
        rw [hstep_eq]
        have hlt : (k + 1) / 2 < 2 ^ s := by
          have : 2 ^ (s + 1) = 2 * 2 ^ s := by rw [pow_succ]; ring
          omega
        have hrec := ih ((k + 1) / 2) (5 * mult) (acc + mult * cond (natIsZero ((k + 1) % 2)) 3 4) hlt
        dsimp only at hrec ⊢
        rw [hrec]
        have hdig_eq : cond (natIsZero ((k + 1) % 2)) 3 4 = if (k + 1) % 2 = 0 then 3 else 4 := by
          cases hmod : (k + 1) % 2 <;> simp [natIsZero]
        rw [hdig_eq, trListEnc_pos (k + 1) (Nat.succ_pos k)]; ring
  exact (hout.comp hiter).of_eq fun m => by
    have hlt : m < 2 ^ m := Nat.lt_two_pow_self
    simpa using hinv m m 1 0 hlt

lemma computable_nat_pow2 : Computable (fun n : ℕ => 2 ^ n) := by
  have h : Computable (fun n : ℕ => (fun x : ℕ => 2 * x)^[n] 1) :=
    computable_iterate Computable.id (Computable.const 1)
      (Primrec.nat_mul.to_comp.comp (Computable.const 2) Computable.id)
  exact h.of_eq fun n => by
    induction n with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, pow_succ, mul_comm]

/-!
## Part 4: Embedding `GL₁₀(ℤ) ↪ GL₁₀(ℤ[t, t⁻¹])`, Computable Term-Lists, and `OMA.disproof`
-/

def idxEquiv : Idx ≃ Fin 10 where
  toFun p := ⟨2 * p.1.val + p.2.toNat, by have := p.1.isLt; cases p.2 <;> simp <;> omega⟩
  invFun k := (⟨k.val / 2, by omega⟩, k.val % 2 == 1)
  left_inv p := by
    rcases p with ⟨v, b⟩
    fin_cases v <;> cases b <;> rfl
  right_inv k := by
    fin_cases k <;> rfl

/-- Embed `GL Idx ℤ` into `GL (Fin 10) (LaurentPolynomial ℤ)` via reindexing and constant polynomials. -/
noncomputable def embedRingHom : Matrix Idx Idx ℤ →+* Matrix (Fin 10) (Fin 10) (LaurentPolynomial ℤ) where
  toFun A := Matrix.of fun i j => LaurentPolynomial.C (A (idxEquiv.symm i) (idxEquiv.symm j))
  map_one' := by
    apply Matrix.ext; intro i j
    simp only [Matrix.of_apply, Matrix.one_apply, idxEquiv.symm.injective.eq_iff]
    split_ifs <;> simp
  map_mul' A B := by
    apply Matrix.ext; intro i j
    simp only [Matrix.of_apply, Matrix.mul_apply, map_sum, map_mul]
    exact (Equiv.sum_comp idxEquiv.symm (fun k =>
      LaurentPolynomial.C (A (idxEquiv.symm i) k) * LaurentPolynomial.C (B k (idxEquiv.symm j)))).symm
  map_zero' := by apply Matrix.ext; intro i j; simp
  map_add' A B := by apply Matrix.ext; intro i j; simp

lemma embedRingHom_apply (A : Matrix Idx Idx ℤ) (i j : Fin 10) :
    embedRingHom A i j = LaurentPolynomial.C (A (idxEquiv.symm i) (idxEquiv.symm j)) := rfl

noncomputable def embedGL :
    Matrix.GeneralLinearGroup Idx ℤ →* Matrix.GeneralLinearGroup (Fin 10) (LaurentPolynomial ℤ) :=
  Units.map embedRingHom.toMonoidHom

lemma embedGL_injective : Function.Injective embedGL := by
  intro A B h
  apply Units.ext
  apply Matrix.ext; intro p q
  have hij := congrArg
    (fun (M : Matrix.GeneralLinearGroup (Fin 10) (LaurentPolynomial ℤ)) =>
      AddMonoidAlgebra.coeff ((M : Matrix (Fin 10) (Fin 10) (LaurentPolynomial ℤ)) (idxEquiv p) (idxEquiv q)) 0) h
  simp only [embedGL, Units.coe_map, MonoidHom.coe_coe, RingHom.toMonoidHom_eq_coe,
    embedRingHom_apply, Equiv.symm_apply_apply, LaurentPolynomial.C_apply, ↓reduceIte] at hij
  exact hij

/-- Represent a `10 × 10` integer matrix as a 100-element list of `(a, b) : ℕ × ℕ` denoting `a - b : ℤ`! -/
abbrev ZPair := ℕ × ℕ

def zpVal (p : ZPair) : ℤ := (p.1 : ℤ) - (p.2 : ℤ)

def zpAdd (p q : ZPair) : ZPair := (p.1 + q.1, p.2 + q.2)

def zpMul (p q : ZPair) : ZPair := (p.1 * q.1 + p.2 * q.2, p.1 * q.2 + p.2 * q.1)

lemma zpVal_add (p q : ZPair) : zpVal (zpAdd p q) = zpVal p + zpVal q := by
  simp [zpVal, zpAdd]; ring

lemma zpVal_mul (p q : ZPair) : zpVal (zpMul p q) = zpVal p * zpVal q := by
  simp [zpVal, zpMul]; ring

def zpOfInt (z : ℤ) : ZPair :=
  if 0 ≤ z then (z.toNat, 0) else (0, (-z).toNat)

lemma zpVal_ofInt (z : ℤ) : zpVal (zpOfInt z) = z := by
  unfold zpOfInt zpVal
  split_ifs with h <;> simp <;> omega

def zMatToList (A : Matrix (Fin 10) (Fin 10) ℤ) : List ZPair :=
  (List.finRange 100).map fun k => zpOfInt (A ⟨k.val / 10, by omega⟩ ⟨k.val % 10, by omega⟩)

def listGetZP (L : List ZPair) (idx : ℕ) : ZPair :=
  match idx, L with
  | _, [] => (0, 0)
  | 0, x :: _ => x
  | n + 1, _ :: xs => listGetZP xs n

lemma listGetZP_zMatToList (A : Matrix (Fin 10) (Fin 10) ℤ) (i j : Fin 10) :
    zpVal (listGetZP (zMatToList A) (10 * i.val + j.val)) = A i j := by
  have hget : ∀ (L : List ZPair) (n : ℕ) (hn : n < L.length), listGetZP L n = L[n] := by
    intro L
    induction L with
    | nil => intro n hn; cases hn
    | cons x xs ih =>
      intro n hn
      cases n with
      | zero => rfl
      | succ m => exact ih m (Nat.lt_of_succ_lt_succ hn)
  have hlt : 10 * i.val + j.val < (zMatToList A).length := by
    simp [zMatToList]; omega
  rw [hget _ _ hlt]
  simp only [zMatToList, List.getElem_map, List.getElem_finRange, Fin.val_cast, zpVal_ofInt]
  have hi : (10 * i.val + j.val) / 10 = i.val := by omega
  have hj : (10 * i.val + j.val) % 10 = j.val := by omega
  congr 1
  · exact Fin.ext hi
  · exact Fin.ext hj

def zpSum : List ZPair → ZPair
  | [] => (0, 0)
  | x :: xs => zpAdd x (zpSum xs)

lemma zpVal_sum (L : List ZPair) : zpVal (zpSum L) = (L.map zpVal).sum := by
  induction L with
  | nil => rfl
  | cons x xs ih => simp [zpSum, zpVal_add, ih]

def zpDotLeft (row : Fin 10 → ZPair) (L : List ZPair) (j : Fin 10) : ZPair :=
  zpSum ((List.finRange 10).map fun r => zpMul (row r) (listGetZP L (10 * r.val + j.val)))

def zpDotRight (L : List ZPair) (col : Fin 10 → ZPair) (i : Fin 10) : ZPair :=
  zpSum ((List.finRange 10).map fun r => zpMul (listGetZP L (10 * i.val + r.val)) (col r))

def mulLeftConst (A : Matrix (Fin 10) (Fin 10) ℤ) (L : List ZPair) : List ZPair :=
  (List.finRange 100).map fun k =>
    zpDotLeft (fun r => zpOfInt (A ⟨k.val / 10, by omega⟩ r)) L ⟨k.val % 10, by omega⟩

def mulRightConst (B : Matrix (Fin 10) (Fin 10) ℤ) (L : List ZPair) : List ZPair :=
  (List.finRange 100).map fun k =>
    zpDotRight L (fun r => zpOfInt (B r ⟨k.val % 10, by omega⟩)) ⟨k.val / 10, by omega⟩

lemma listGetZP_eq_getElem (M : List ZPair) (n : ℕ) (hn : n < M.length) :
    listGetZP M n = M[n] := by
  induction M generalizing n with
  | nil => cases hn
  | cons x xs ih =>
    cases n with
    | zero => rfl
    | succ d => exact ih d (Nat.lt_of_succ_lt_succ hn)

lemma mulLeftConst_eq (A U : Matrix (Fin 10) (Fin 10) ℤ) (L : List ZPair)
    (hL : ∀ a b : Fin 10, zpVal (listGetZP L (10 * a.val + b.val)) = U a b) :
    ∀ i j : Fin 10, zpVal (listGetZP (mulLeftConst A L) (10 * i.val + j.val)) = (A * U) i j := by
  intro i j
  unfold mulLeftConst
  have hlt : 10 * i.val + j.val <
      ((List.finRange 100).map fun k =>
        zpDotLeft (fun r => zpOfInt (A ⟨k.val / 10, by omega⟩ r)) L ⟨k.val % 10, by omega⟩).length := by
    simp; omega
  rw [listGetZP_eq_getElem _ _ hlt, List.getElem_map, List.getElem_finRange]
  simp only [Fin.val_cast, zpDotLeft, zpVal_sum, List.map_map]
  have hi : (⟨(10 * i.val + j.val) / 10, by omega⟩ : Fin 10) = i := Fin.ext (by dsimp; omega)
  have hj : (10 * i.val + j.val) % 10 = j.val := by omega
  rw [hi, hj, Matrix.mul_apply, Fin.sum_univ_def]
  congr 1; apply List.map_congr_left; intro r _
  dsimp only [Function.comp_apply]
  rw [zpVal_mul, zpVal_ofInt, hL r j]

lemma mulRightConst_eq (B U : Matrix (Fin 10) (Fin 10) ℤ) (L : List ZPair)
    (hL : ∀ a b : Fin 10, zpVal (listGetZP L (10 * a.val + b.val)) = U a b) :
    ∀ i j : Fin 10, zpVal (listGetZP (mulRightConst B L) (10 * i.val + j.val)) = (U * B) i j := by
  intro i j
  unfold mulRightConst
  have hlt : 10 * i.val + j.val <
      ((List.finRange 100).map fun k =>
        zpDotRight L (fun r => zpOfInt (B r ⟨k.val % 10, by omega⟩)) ⟨k.val / 10, by omega⟩).length := by
    simp; omega
  rw [listGetZP_eq_getElem _ _ hlt, List.getElem_map, List.getElem_finRange]
  simp only [Fin.val_cast, zpDotRight, zpVal_sum, List.map_map]
  have hi : (10 * i.val + j.val) / 10 = i.val := by omega
  have hj : (⟨(10 * i.val + j.val) % 10, by omega⟩ : Fin 10) = j := Fin.ext (by dsimp; omega)
  rw [hi, hj, Matrix.mul_apply, Fin.sum_univ_def]
  congr 1; apply List.map_congr_left; intro r _
  dsimp only [Function.comp_apply]
  rw [zpVal_mul, hL i r, zpVal_ofInt]

def conjStep (B Binv : Matrix (Fin 10) (Fin 10) ℤ) (L : List ZPair) : List ZPair :=
  mulRightConst Binv (mulLeftConst B L)

def conjPow (B Binv E : Matrix (Fin 10) (Fin 10) ℤ) (n : ℕ) : List ZPair :=
  (conjStep B Binv)^[n] (zMatToList E)

lemma conjPow_eq (B Binv E : Matrix (Fin 10) (Fin 10) ℤ) (n : ℕ) :
    ∀ i j : Fin 10, zpVal (listGetZP (conjPow B Binv E n) (10 * i.val + j.val)) = (B ^ n * E * Binv ^ n) i j := by
  induction n with
  | zero =>
    intro i j
    simp only [conjPow, Function.iterate_zero, id_eq, pow_zero, one_mul, mul_one, listGetZP_zMatToList]
  | succ k ih =>
    intro i j
    have hstep : conjPow B Binv E (k + 1) = mulRightConst Binv (mulLeftConst B (conjPow B Binv E k)) := by
      simp only [conjPow, Function.iterate_succ_apply', conjStep]
    rw [hstep]
    have hmul := mulRightConst_eq Binv (B * (B ^ k * E * Binv ^ k))
      (mulLeftConst B (conjPow B Binv E k))
      (mulLeftConst_eq B (B ^ k * E * Binv ^ k) (conjPow B Binv E k) ih) i j
    rw [hmul]
    have hmat : B * (B ^ k * E * Binv ^ k) * Binv = B ^ (k + 1) * E * Binv ^ (k + 1) := by
      rw [pow_succ', pow_succ]; simp only [mul_assoc]
    rw [hmat]

def zpToInt (p : ZPair) : ℤ :=
  if p.2 ≤ p.1 then Int.ofNat (p.1 - p.2) else Int.negSucc (p.2 - p.1 - 1)

lemma zpToInt_eq_zpVal (p : ZPair) : zpToInt p = zpVal p := by
  unfold zpToInt zpVal
  split_ifs with h
  · simp only [Int.ofNat_eq_natCast]; omega
  · simp only [Int.negSucc_eq]; omega

def termsOfZPList (L : List ZPair) : List (Fin 10 × Fin 10 × ℤ × ℤ) :=
  (List.finRange 100).map fun k =>
    (⟨k.val / 10, by omega⟩, ⟨k.val % 10, by omega⟩, (0 : ℤ), zpToInt (listGetZP L k.val))

lemma coeff_termsOfZPList (L : List ZPair) (A : Matrix (Fin 10) (Fin 10) ℤ)
    (hL : ∀ i j : Fin 10, zpVal (listGetZP L (10 * i.val + j.val)) = A i j)
    (i j : Fin 10) (e : ℤ) :
    OMA.S_mo_359671.coefficientFromTerms (termsOfZPList L) i j e =
      AddMonoidAlgebra.coeff (LaurentPolynomial.C (A i j)) e := by
  unfold OMA.S_mo_359671.coefficientFromTerms termsOfZPList
  rw [List.map_map, LaurentPolynomial.C_apply]
  have hsum : ∀ (l : List (Fin 100)), l.Nodup →
      (l.map fun k : Fin 100 =>
        if (⟨k.val / 10, by omega⟩ : Fin 10) = i ∧ (⟨k.val % 10, by omega⟩ : Fin 10) = j ∧ (0 : ℤ) = e
        then zpToInt (listGetZP L k.val) else 0).sum =
      if (⟨10 * i.val + j.val, by omega⟩ : Fin 100) ∈ l ∧ e = 0 then A i j else 0 := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons x xs ih =>
      intro hnd
      rcases List.nodup_cons.mp hnd with ⟨hx, hnd'⟩
      rw [List.map_cons, List.sum_cons, ih hnd']
      have hcond : ((⟨x.val / 10, by omega⟩ : Fin 10) = i ∧ (⟨x.val % 10, by omega⟩ : Fin 10) = j) ↔
          x = ⟨10 * i.val + j.val, by omega⟩ := by
        constructor
        · rintro ⟨h1, h2⟩
          have hv1 := congrArg Fin.val h1; have hv2 := congrArg Fin.val h2
          dsimp only at hv1 hv2
          have := x.isLt; have := i.isLt; have := j.isLt
          exact Fin.ext (by dsimp only; omega)
        · intro h; subst h; exact ⟨Fin.ext (by dsimp; omega), Fin.ext (by dsimp; omega)⟩
      by_cases hxeq : x = ⟨10 * i.val + j.val, by omega⟩
      · subst hxeq
        have h1 : (⟨(10 * i.val + j.val) / 10, by omega⟩ : Fin 10) = i := Fin.ext (by dsimp; omega)
        have h2 : (⟨(10 * i.val + j.val) % 10, by omega⟩ : Fin 10) = j := Fin.ext (by dsimp; omega)
        by_cases he : e = 0
        · subst he
          simp only [h1, h2, true_and, ↓reduceIte, List.mem_cons, true_or, hx, false_and, add_zero,
            zpToInt_eq_zpVal, hL]
        · have he' : (0 : ℤ) ≠ e := Ne.symm he
          simp [h1, he, he']
      · have hnot : ¬ ((⟨x.val / 10, by omega⟩ : Fin 10) = i ∧ (⟨x.val % 10, by omega⟩ : Fin 10) = j) :=
          fun hc => hxeq (hcond.mp hc)
        have hif : (if (⟨x.val / 10, by omega⟩ : Fin 10) = i ∧ (⟨x.val % 10, by omega⟩ : Fin 10) = j ∧
            (0 : ℤ) = e then zpToInt (listGetZP L x.val) else 0) = 0 := by
          split_ifs with hc
          · exact (hnot ⟨hc.1, hc.2.1⟩).elim
          · rfl
        rw [hif, zero_add]
        simp [List.mem_cons, Ne.symm hxeq]
  have hmem : (⟨10 * i.val + j.val, by omega⟩ : Fin 100) ∈ List.finRange 100 := List.mem_finRange _
  have hres := hsum (List.finRange 100) (List.nodup_finRange 100)
  have hcomp : ((fun x : Fin 10 × Fin 10 × ℤ × ℤ =>
      if x.1 = i ∧ x.2.1 = j ∧ x.2.2.1 = e then x.2.2.2 else 0) ∘ fun k : Fin 100 =>
      (⟨k.val / 10, by omega⟩, ⟨k.val % 10, by omega⟩, (0 : ℤ), zpToInt (listGetZP L k.val))) =
      (fun k : Fin 100 =>
        if (⟨k.val / 10, by omega⟩ : Fin 10) = i ∧ (⟨k.val % 10, by omega⟩ : Fin 10) = j ∧ (0 : ℤ) = e
        then zpToInt (listGetZP L k.val) else 0) := rfl
  rw [hcomp]
  simpa [hmem] using hres

/-! ### Computability of `mulZPList`, `powZPList`, `termsOfZPList` -/

lemma computable_list_map_const {α β γ : Type*} [Primcodable α] [Primcodable γ]
    (l : List β) (f : α → β → γ) (hf : ∀ b ∈ l, Computable (fun a => f a b)) :
    Computable (fun a => l.map (f a)) := by
  induction l with
  | nil => exact Computable.const []
  | cons b bs ih =>
    exact Primrec.list_cons.to_comp.comp
      (hf b List.mem_cons_self) (ih fun b' hb' => hf b' (List.mem_cons_of_mem b hb'))

lemma computable_listGetZP (idx : ℕ) : Computable (fun L : List ZPair => listGetZP L idx) := by
  induction idx with
  | zero =>
    have heq : (fun L : List ZPair => listGetZP L 0) = fun L => L.head?.getD (0, 0) := by
      funext L; cases L <;> rfl
    rw [heq]
    exact Primrec.option_getD.to_comp.comp Primrec.list_head?.to_comp (Computable.const (0, 0))
  | succ n ih =>
    have heq : (fun L : List ZPair => listGetZP L (n + 1)) = fun L => listGetZP L.tail n := by
      funext L; cases L <;> rfl
    rw [heq]
    exact ih.comp Primrec.list_tail.to_comp

lemma computable_zpAdd : Computable (fun p : ZPair × ZPair => zpAdd p.1 p.2) :=
  (Primrec.nat_add.to_comp.comp (Computable.fst.comp Computable.fst)
    (Computable.fst.comp Computable.snd)).pair
  (Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.fst)
    (Computable.snd.comp Computable.snd))

lemma computable_zpMul : Computable (fun p : ZPair × ZPair => zpMul p.1 p.2) := by
  have a1 : Computable (fun p : ZPair × ZPair => p.1.1) := Computable.fst.comp Computable.fst
  have b1 : Computable (fun p : ZPair × ZPair => p.1.2) := Computable.snd.comp Computable.fst
  have a2 : Computable (fun p : ZPair × ZPair => p.2.1) := Computable.fst.comp Computable.snd
  have b2 : Computable (fun p : ZPair × ZPair => p.2.2) := Computable.snd.comp Computable.snd
  exact (Primrec.nat_add.to_comp.comp
      (Primrec.nat_mul.to_comp.comp a1 a2) (Primrec.nat_mul.to_comp.comp b1 b2)).pair
    (Primrec.nat_add.to_comp.comp
      (Primrec.nat_mul.to_comp.comp a1 b2) (Primrec.nat_mul.to_comp.comp b1 a2))

lemma computable_zpSum_const {α β : Type*} [Primcodable α]
    (l : List β) (f : α → β → ZPair) (hf : ∀ b ∈ l, Computable (fun a => f a b)) :
    Computable (fun a => zpSum (l.map (f a))) := by
  induction l with
  | nil => exact Computable.const (0, 0)
  | cons b bs ih =>
    exact computable_zpAdd.comp
      ((hf b List.mem_cons_self).pair (ih fun b' hb' => hf b' (List.mem_cons_of_mem b hb')))

lemma computable_zpDotLeft (row : Fin 10 → ZPair) (j : Fin 10) :
    Computable (fun L : List ZPair => zpDotLeft row L j) :=
  computable_zpSum_const (List.finRange 10)
    (fun (L : List ZPair) (r : Fin 10) => zpMul (row r) (listGetZP L (10 * r.val + j.val)))
    fun r _ => computable_zpMul.comp ((Computable.const (row r)).pair (computable_listGetZP (10 * r.val + j.val)))

lemma computable_zpDotRight (col : Fin 10 → ZPair) (i : Fin 10) :
    Computable (fun L : List ZPair => zpDotRight L col i) :=
  computable_zpSum_const (List.finRange 10)
    (fun (L : List ZPair) (r : Fin 10) => zpMul (listGetZP L (10 * i.val + r.val)) (col r))
    fun r _ => computable_zpMul.comp ((computable_listGetZP (10 * i.val + r.val)).pair (Computable.const (col r)))

lemma computable_mulLeftConst (A : Matrix (Fin 10) (Fin 10) ℤ) :
    Computable (mulLeftConst A) :=
  computable_list_map_const (List.finRange 100)
    (fun (L : List ZPair) (k : Fin 100) =>
      zpDotLeft (fun r => zpOfInt (A ⟨k.val / 10, by omega⟩ r)) L ⟨k.val % 10, by omega⟩)
    fun k _ => computable_zpDotLeft (fun r => zpOfInt (A ⟨k.val / 10, by omega⟩ r)) ⟨k.val % 10, by omega⟩

lemma computable_mulRightConst (B : Matrix (Fin 10) (Fin 10) ℤ) :
    Computable (mulRightConst B) :=
  computable_list_map_const (List.finRange 100)
    (fun (L : List ZPair) (k : Fin 100) =>
      zpDotRight L (fun r => zpOfInt (B r ⟨k.val % 10, by omega⟩)) ⟨k.val / 10, by omega⟩)
    fun k _ => computable_zpDotRight (fun r => zpOfInt (B r ⟨k.val % 10, by omega⟩)) ⟨k.val / 10, by omega⟩

lemma computable_conjStep (B Binv : Matrix (Fin 10) (Fin 10) ℤ) :
    Computable (conjStep B Binv) :=
  (computable_mulRightConst Binv).comp (computable_mulLeftConst B)

lemma computable_conjPow (B Binv E : Matrix (Fin 10) (Fin 10) ℤ) :
    Computable (conjPow B Binv E) :=
  computable_iterate Computable.id (Computable.const (zMatToList E)) (computable_conjStep B Binv)

lemma computable_zpToInt : Computable zpToInt := by
  have hofNat : Computable Int.ofNat := by
    rw [← Computable.encode_iff]
    have he : (fun n : ℕ => Encodable.encode (Int.ofNat n)) = fun n => 2 * n := by
      funext n
      change Nat.bit false n = 2 * n
      simp [Nat.bit_val]
    rw [he]
    exact Primrec.nat_mul.to_comp.comp (Computable.const 2) Computable.id
  have hnegSucc : Computable Int.negSucc := by
    rw [← Computable.encode_iff]
    have he : (fun n : ℕ => Encodable.encode (Int.negSucc n)) = fun n => 2 * n + 1 := by
      funext n
      change Nat.bit true n = 2 * n + 1
      simp [Nat.bit_val]
    rw [he]
    exact Primrec.nat_add.to_comp.comp
      (Primrec.nat_mul.to_comp.comp (Computable.const 2) Computable.id) (Computable.const 1)
  have h1 : Computable (fun p : ZPair => Int.ofNat (p.1 - p.2)) :=
    hofNat.comp (Primrec.nat_sub.to_comp.comp Computable.fst Computable.snd)
  have h2 : Computable (fun p : ZPair => Int.negSucc (p.2 - p.1 - 1)) :=
    hnegSucc.comp (Primrec.nat_sub.to_comp.comp
      (Primrec.nat_sub.to_comp.comp Computable.snd Computable.fst) (Computable.const 1))
  have hcond : Computable (fun p : ZPair =>
      cond (natIsZero (p.2 - p.1)) (Int.ofNat (p.1 - p.2)) (Int.negSucc (p.2 - p.1 - 1))) :=
    Computable.cond (computable_natIsZero.comp (Primrec.nat_sub.to_comp.comp Computable.snd Computable.fst)) h1 h2
  exact hcond.of_eq fun p => by
    unfold zpToInt
    by_cases h : p.2 ≤ p.1
    · have hsub : p.2 - p.1 = 0 := Nat.sub_eq_zero_of_le h
      simp [h, hsub, natIsZero]
    · have hpos : 0 < p.2 - p.1 := Nat.sub_pos_of_lt (Nat.lt_of_not_ge h)
      cases hsub : p.2 - p.1 with
      | zero => omega
      | succ k => simp [h, natIsZero]

lemma computable_termsOfZPList : Computable termsOfZPList := by
  exact computable_list_map_const (List.finRange 100)
    (fun (L : List ZPair) (k : Fin 100) =>
      ((⟨k.val / 10, by omega⟩ : Fin 10), (⟨k.val % 10, by omega⟩ : Fin 10), (0 : ℤ),
        zpToInt (listGetZP L k.val)))
    fun k _ =>
      (Computable.const (⟨k.val / 10, by omega⟩ : Fin 10)).pair
        ((Computable.const (⟨k.val % 10, by omega⟩ : Fin 10)).pair
          ((Computable.const (0 : ℤ)).pair (computable_zpToInt.comp (computable_listGetZP k.val))))

def conjZPList (B Binv E : Matrix (Fin 10) (Fin 10) ℤ) (t0 : ℕ) (initN : ℕ → ℕ) (m : ℕ) : List ZPair :=
  if t0 ≤ initN m then conjPow B Binv E (initN m - t0)
  else conjPow Binv B E (t0 - initN m)

lemma computable_conjZPList (B Binv E : Matrix (Fin 10) (Fin 10) ℤ) (t0 : ℕ) {initN : ℕ → ℕ}
    (hinitN : Computable initN) : Computable (conjZPList B Binv E t0 initN) := by
  have hdiff1 : Computable (fun m => initN m - t0) :=
    Primrec.nat_sub.to_comp.comp hinitN (Computable.const t0)
  have hdiff2 : Computable (fun m => t0 - initN m) :=
    Primrec.nat_sub.to_comp.comp (Computable.const t0) hinitN
  have hpos : Computable (fun m => conjPow B Binv E (initN m - t0)) :=
    (computable_conjPow B Binv E).comp hdiff1
  have hneg : Computable (fun m => conjPow Binv B E (t0 - initN m)) :=
    (computable_conjPow Binv B E).comp hdiff2
  have hz_cond : Computable (fun m =>
      cond (natIsZero (t0 - initN m)) (conjPow B Binv E (initN m - t0)) (conjPow Binv B E (t0 - initN m))) :=
    Computable.cond (computable_natIsZero.comp hdiff2) hpos hneg
  exact hz_cond.of_eq fun m => by
    unfold conjZPList
    by_cases h : t0 ≤ initN m
    · have hsub : t0 - initN m = 0 := Nat.sub_eq_zero_of_le h
      simp [h, hsub, natIsZero]
    · have hpos' : 0 < t0 - initN m := Nat.sub_pos_of_lt (Nat.lt_of_not_ge h)
      cases hsub : t0 - initN m with
      | zero => omega
      | succ k => simp [h, natIsZero]

lemma reidx_mul (U V : Matrix Idx Idx ℤ) :
    Matrix.reindex idxEquiv idxEquiv (U * V) =
      Matrix.reindex idxEquiv idxEquiv U * Matrix.reindex idxEquiv idxEquiv V := by
  ext a b
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
  exact (Equiv.sum_comp idxEquiv.symm (fun r => U (idxEquiv.symm a) r * V r (idxEquiv.symm b))).symm

lemma reidx_one : Matrix.reindex idxEquiv idxEquiv (1 : Matrix Idx Idx ℤ) = 1 := by
  ext a b
  simp [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply, idxEquiv.symm.injective.eq_iff]

lemma reidx_pow (U : Matrix Idx Idx ℤ) (d : ℕ) :
    Matrix.reindex idxEquiv idxEquiv (U ^ d) = (Matrix.reindex idxEquiv idxEquiv U) ^ d := by
  induction d with
  | zero => simp [reidx_one]
  | succ r ih => rw [pow_succ, pow_succ, reidx_mul, ih]

lemma conjZPList_terms_spec (gB gE : Matrix.GeneralLinearGroup Idx ℤ) (t0 : ℕ) (initN : ℕ → ℕ)
    (m : ℕ) (i j : Fin 10) (e : ℤ) :
    let Bmat := Matrix.reindex idxEquiv idxEquiv gB.val
    let BinvMat := Matrix.reindex idxEquiv idxEquiv gB⁻¹.val
    let Emat := Matrix.reindex idxEquiv idxEquiv gE.val
    let k : ℤ := (initN m : ℤ) - (t0 : ℤ)
    OMA.S_mo_359671.coefficientFromTerms (termsOfZPList (conjZPList Bmat BinvMat Emat t0 initN m)) i j e =
      AddMonoidAlgebra.coeff
        ((embedGL (gB ^ k * gE * gB ^ (-k)) : Matrix (Fin 10) (Fin 10) (LaurentPolynomial ℤ)) i j) e := by
  dsimp only
  let Bmat := Matrix.reindex idxEquiv idxEquiv gB.val
  let BinvMat := Matrix.reindex idxEquiv idxEquiv gB⁻¹.val
  let Emat := Matrix.reindex idxEquiv idxEquiv gE.val
  let k : ℤ := (initN m : ℤ) - (t0 : ℤ)
  let M0 : Matrix (Fin 10) (Fin 10) ℤ := Matrix.reindex idxEquiv idxEquiv (gB ^ k * gE * gB ^ (-k)).val
  have hω_entry : (embedGL (gB ^ k * gE * gB ^ (-k)) : Matrix (Fin 10) (Fin 10) (LaurentPolynomial ℤ)) i j =
      LaurentPolynomial.C (M0 i j) := by
    simp only [embedGL, Units.coe_map, MonoidHom.coe_coe, RingHom.toMonoidHom_eq_coe,
      embedRingHom_apply, M0, Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [hω_entry]
  apply coeff_termsOfZPList (conjZPList Bmat BinvMat Emat t0 initN m) M0
  intro x y
  by_cases hle : t0 ≤ initN m
  · set d : ℕ := initN m - t0
    have hk : k = (d : ℤ) := by dsimp [k, d]; omega
    have hg : gB ^ k * gE * gB ^ (-k) = gB ^ d * gE * gB⁻¹ ^ d := by
      rw [hk, zpow_natCast, zpow_neg, zpow_natCast, inv_pow]
    have hM0 : M0 = Bmat ^ d * Emat * BinvMat ^ d := by
      change Matrix.reindex idxEquiv idxEquiv (gB ^ k * gE * gB ^ (-k)).val =
        (Matrix.reindex idxEquiv idxEquiv gB.val) ^ d *
        (Matrix.reindex idxEquiv idxEquiv gE.val) *
        (Matrix.reindex idxEquiv idxEquiv gB⁻¹.val) ^ d
      rw [hg, Units.val_mul, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val,
        reidx_mul, reidx_mul, reidx_pow, reidx_pow]
    rw [hM0]
    simp only [conjZPList, if_pos hle]
    exact conjPow_eq Bmat BinvMat Emat d x y
  · set d : ℕ := t0 - initN m
    have hk : k = -(d : ℤ) := by dsimp [k, d]; omega
    have hg : gB ^ k * gE * gB ^ (-k) = gB⁻¹ ^ d * gE * gB ^ d := by
      rw [hk, neg_neg, zpow_neg, zpow_natCast, inv_pow]
    have hM0 : M0 = BinvMat ^ d * Emat * Bmat ^ d := by
      change Matrix.reindex idxEquiv idxEquiv (gB ^ k * gE * gB ^ (-k)).val =
        (Matrix.reindex idxEquiv idxEquiv gB⁻¹.val) ^ d *
        (Matrix.reindex idxEquiv idxEquiv gE.val) *
        (Matrix.reindex idxEquiv idxEquiv gB.val) ^ d
      rw [hg, Units.val_mul, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val,
        reidx_mul, reidx_mul, reidx_pow, reidx_pow]
    rw [hM0]
    simp only [conjZPList, if_neg hle]
    exact conjPow_eq BinvMat Bmat Emat d x y

lemma embedGL_H_fg_free (rules : List ProgRule) (t : ℤ)
    (hdisj : DisjointSources rules) (hsink : NotInSources rules t) :
    let H := (Hgrp rules t).map embedGL
    (H.FG ∧ IsFreeGroup H) ∧
    ∀ k : ℤ, embedGL (genGL 1 ^ k * genGL 4 * genGL 1 ^ (-k)) ∈ H ↔ RuleEquiv rules (t + k) t := by
  obtain ⟨hHfg, hHfree, hHmem⟩ := kazachkov_matrix_realization rules t hdisj hsink
  let H := (Hgrp rules t).map embedGL
  have hH_fg : H.FG := by
    classical
    obtain ⟨S, hS⟩ := hHfg
    refine ⟨S.image embedGL, ?_⟩
    rw [Finset.coe_image, ← MonoidHom.map_closure, hS]
  have hH_free : IsFreeGroup H := by
    let f : Hgrp rules t →* H :=
      { toFun := fun g => ⟨embedGL g.1, ⟨g.1, g.2, rfl⟩⟩
        map_one' := Subtype.ext (map_one embedGL)
        map_mul' := fun x y => Subtype.ext (map_mul embedGL x.1 y.1) }
    let e : Hgrp rules t ≃* H :=
      MulEquiv.ofBijective f
        ⟨fun x y h => Subtype.ext (embedGL_injective (congrArg Subtype.val h)),
         fun ⟨_, ⟨g, hg, rfl⟩⟩ => ⟨⟨g, hg⟩, rfl⟩⟩
    exact IsFreeGroup.ofMulEquiv e
  refine ⟨⟨hH_fg, hH_free⟩, fun k => ?_⟩
  rw [← hHmem k]
  simp only [H, Subgroup.mem_map]
  constructor
  · rintro ⟨g, hg, heq⟩; rw [← embedGL_injective heq]; exact hg
  · intro h; exact ⟨_, h, rfl⟩

end MO359671Disproof

open MO359671Disproof in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_359671.main) := by
  intro hmain
  obtain ⟨c, hc_undec⟩ := exists_undecidable_tm2
  have hM : 0 < tm2Card c := tm2Card_pos c
  let prog := tm2Prog c
  let rules := cmRules hM prog
  have hdisj : DisjointSources rules := cmRules_disjointSources hM prog
  let haltCfg : CMCfg (tm2Card c) :=
    (tm2HaltedState c none, encStacks (Turing.PartrecToTM2.K'.elim (Turing.PartrecToTM2.trList [0]) [] [] []))
  have hhalt_prog : prog haltCfg.1 = .halt := tm2Prog_halted c none
  let t0 : ℕ := encCM haltCfg
  have hsink : NotInSources rules (t0 : ℤ) := cmRules_notInSources hM prog haltCfg hhalt_prog
  obtain ⟨hH, hHmem⟩ := embedGL_H_fg_free rules (t0 : ℤ) hdisj hsink
  obtain ⟨test, htest_comp, htest_spec⟩ := hmain 10 ((Hgrp rules (t0 : ℤ)).map embedGL) hH
  let q0 : Fin (tm2Card c) :=
    tm2ActiveState c (Turing.PartrecToTM2.tr (Turing.PartrecToTM2.trNormal c .halt))
      (tr_mem_suppSt c (init_label_mem_suppL c)) none .run
  let initN : ℕ → ℕ := fun m => q0.val + tm2Card c * 2 ^ trListEnc m
  have hinitN_eq : ∀ m, initN m =
      encCM (embedTM2Cfg c (Turing.PartrecToTM2.init c [m])
        (by intro l hl; cases hl; exact init_label_mem_suppL c)) := by
    intro m
    simp only [initN, encCM, embedTM2Cfg, Turing.PartrecToTM2.init, q0, encCounters, encStacks,
      Turing.PartrecToTM2.K'.elim, encStack, pow_zero, mul_one, trListEnc_eq]
  have hinitN_comp : Computable initN :=
    Primrec.nat_add.to_comp.comp (Computable.const q0.val)
      (Primrec.nat_mul.to_comp.comp (Computable.const (tm2Card c))
        (computable_nat_pow2.comp computable_trListEnc))
  let Bmat : Matrix (Fin 10) (Fin 10) ℤ := Matrix.reindex idxEquiv idxEquiv (genGL 1).val
  let BinvMat : Matrix (Fin 10) (Fin 10) ℤ := Matrix.reindex idxEquiv idxEquiv (genGL 1)⁻¹.val
  let Emat : Matrix (Fin 10) (Fin 10) ℤ := Matrix.reindex idxEquiv idxEquiv (genGL 4).val
  let ts : ℕ → List (Fin 10 × Fin 10 × ℤ × ℤ) := fun m =>
    termsOfZPList (conjZPList Bmat BinvMat Emat t0 initN m)
  have hts_comp : Computable ts :=
    computable_termsOfZPList.comp (computable_conjZPList Bmat BinvMat Emat t0 hinitN_comp)
  apply hc_undec
  rw [ComputablePred.computable_iff]
  refine ⟨fun m => test (ts m), htest_comp.comp hts_comp, funext fun m => propext ?_⟩
  let k : ℤ := (initN m : ℤ) - (t0 : ℤ)
  have h1 := htest_spec (embedGL (genGL 1 ^ k * genGL 4 * genGL 1 ^ (-k))) (ts m)
    (conjZPList_terms_spec (genGL 1) (genGL 4) t0 initN m)
  have h2 := hHmem k
  have hadd : (t0 : ℤ) + k = (initN m : ℤ) := by dsimp [k]; ring
  rw [hadd, hinitN_eq m] at h2
  have h3 := cm_ruleEquiv_iff hM prog
    (embedTM2Cfg c (Turing.PartrecToTM2.init c [m])
      (by intro l hl; cases hl; exact init_label_mem_suppL c))
    haltCfg hhalt_prog
  have h4 := tm2_reaches_iff_cm_reaches c (Turing.PartrecToTM2.init c [m])
    (by intro l hl; cases hl; exact init_label_mem_suppL c) [0]
  exact (h1.trans (h2.trans (h3.trans h4.symm))).symm

