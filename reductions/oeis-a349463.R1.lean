import OMAStatements.S_oeis_a349463
import Mathlib

-- Reduction oeis-a349463.R1 of A349463: The b_i coefficients of the standard form decomposition of U(1,X), the Ulam sequence starting with 1, X in the ordered abelian gro
-- Credit: @Zihanbubu
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Finite certificates for the rigidity of an Ulam prefix

Source: OEIS A349463. Compare Hinman, Kuca, Schlesinger and
Sheydvasser, The unreasonable rigidity of Ulam sequences.
We do not assume an eventual rigidity theorem.

For each symbolic prefix form a list D of affine marks: 0, 1, the
parameter and the endpoints, each shifted by -1, 0 and 1. Write B
for one plus the maximum absolute intercept in D. Only parameters
4 through 4B+2 and sums of two marks (or their successors) need be
checked. The three remaining claims, about coverage, packing and
collisions in the gaps, involve just the given coefficients.
There is no recursion or reference to a numerical Ulam sequence in
any of the inputs. They are still open as the prefix varies.

Key points: it suffices to test the least feasible summand and
its successor. The order of the marks and their reflected copies
therefore detects uniqueness even for overlapping intervals. A
sweep on pair sums preserves this order in every cell, including
singletons. The eventual affine comparisons have an explicit cutoff.
-/

namespace OMA.R_oeis_a349463_R1

open Set OMA.S_oeis_a349463


private def inside (k : ℕ) (L U : ℕ → ℤ) (x : ℤ) : Prop :=
  ∃ i ≤ k, L i ≤ x ∧ x ≤ U i

private def good (k : ℕ) (L U : ℕ → ℤ) (m x : ℤ) : Prop :=
  1 ≤ x ∧ x < m-x ∧ inside k L U x ∧ inside k L U (m-x)

/-- Every feasible left summand is either the bottom of a feasible
interval or witnesses two feasible marked left summands. No disjointness
of the evaluated intervals is needed. -/
private theorem marked {k : ℕ} {L U : ℕ → ℤ} {m : ℤ} {D : ℤ → Prop}
    (one : D 1 ∧ D 2)
    (lo : ∀ i ≤ k, D (L i) ∧ D (L i+1))
    (hi : ∀ i ≤ k, D (m-U i) ∧ D (m-U i+1)) :
    (∃! x, good k L U m x) ↔ ∃! x, D x ∧ good k L U m x := by
  have pick (x) (hx : good k L U m x) :
      ∃ y, (D y ∧ good k L U m y) ∧ (y = x ∨ D (y+1) ∧ good k L U m (y+1)) := by
    obtain ⟨pos,lt,⟨i,ik,il,iu⟩,⟨j,jk,jl,ju⟩⟩ := hx
    let y := max 1 (max (L i) (m-U j))
    have le : y ≤ x := by dsimp [y]; omega
    have bottom : D y ∧ D (y+1) := by
      rcases max_choice (1:ℤ) (max (L i) (m-U j)) with h|h
      · simpa only [y,h,show (1:ℤ)+1=2 by norm_num] using one
      · rcases max_choice (L i) (m-U j) with t|t
        · rw [show y = L i from h.trans t]
          exact lo i ik
        · rw [show y = m-U j from h.trans t]
          exact hi j jk
    have sub (z : ℤ) (yz : y ≤ z) (zx : z ≤ x) : good k L U m z := by
      dsimp [y] at yz
      exact ⟨by omega,by omega,⟨i,ik,by omega,by omega⟩,⟨j,jk,by omega,by omega⟩⟩
    refine ⟨y,⟨bottom.1,sub _ le_rfl le⟩,?_⟩
    by_cases e : y = x
    · exact Or.inl e
    exact Or.inr ⟨bottom.2,sub _ (by omega) (by omega)⟩
  constructor
  · rintro ⟨x,hx,uniq⟩
    obtain ⟨y,hy,_⟩ := pick _ hx
    exact ⟨y,hy,fun z hz => (uniq z hz.2).trans (uniq y hy.2).symm⟩
  · rintro ⟨x,hx,uniq⟩
    refine ⟨x,hx.2,fun z hz => ?_⟩
    obtain ⟨y,hy,h⟩ := pick _ hz
    have e := uniq y hy
    rcases h with rfl|more
    · exact e
    have := uniq _ more
    omega

private theorem pushUnique {R : ℤ → ℤ → Prop} {P Q : ℤ → Prop}
    (ord : ∀ {x y x' y'}, R x x' → R y y' → (x ≤ y ↔ x' ≤ y'))
    (pred : ∀ {x y}, R x y → (P x ↔ Q y))
    (h : ∃! x, (∃ y, R x y) ∧ P x) :
    ∃! y, (∃ x, R x y) ∧ Q y := by
  obtain ⟨x,⟨⟨y,r⟩,p⟩,hu⟩ := h
  refine ⟨y,⟨⟨x,r⟩,(pred r).mp p⟩,?_⟩
  rintro w ⟨⟨z,s⟩,q⟩
  have e := hu z ⟨⟨w,s⟩,(pred s).mpr q⟩
  exact le_antisymm ((ord s r).mp e.le) ((ord r s).mp e.ge)

private def liftR (D : ℤ → ℤ → Prop) (m m' x x' : ℤ) : Prop :=
  D x x' ∨ D (m-x) (m'-x')

private theorem liftOrder {D : ℤ → ℤ → Prop} {m m' : ℤ}
    (ord : ∀ {x y x' y'}, D x x' → D y y' →
     (x ≤ y ↔ x' ≤ y') ∧ (x+y ≤ m ↔ x'+y' ≤ m') ∧ (m ≤ x+y ↔ m' ≤ x'+y')) :
    ∀ {x y x' y'}, liftR D m m' x x' → liftR D m m' y y' → (x ≤ y ↔ x' ≤ y') := by
  rintro x y x' y' (a|a) (b|b)
  · exact (ord a b).1
  · have := (ord a b).2.1
    omega
  · have := (ord a b).2.2
    omega
  · have := (ord b a).1
    omega





private def ruleAt (k : ℕ) (L U : ℕ → ℤ) (n m : ℤ) : Prop :=
  inside k L U m ↔ m = 1 ∨ m = n ∨ n < m ∧ ∃! x, good k L U m x

private theorem transfer {D : ℤ → ℤ → Prop} {m m' n n' : ℤ}
    {k : ℕ} {L U L' U' : ℕ → ℤ}
    (ord : ∀ {x y x' y'}, D x x' → D y y' →
     (x ≤ y ↔ x' ≤ y') ∧ (x+y ≤ m ↔ x'+y' ≤ m') ∧ (m ≤ x+y ↔ m' ≤ x'+y'))
    (zero : D 0 0) (one : D 1 1) (two : D 2 2) (par : D n n')
    (lo : ∀ i ≤ k, D (L i) (L' i) ∧ D (L i+1) (L' i+1))
    (hi : ∀ i ≤ k, D (U i) (U' i) ∧ D (U i-1) (U' i-1) ∧ D (U i+1) (U' i+1))
    (pos : 1 ≤ m) (cap : m ≤ U k+1)
    (test : 1 ≤ m' → m' ≤ U' k+1 → ruleAt k L' U' n' m') :
    ruleAt k L U n m := by
  let R := liftR D m m'
  have flip {x y} (h : R x y) : R (m-x) (m'-y) := by
    rcases h with h|h
    · exact Or.inr (by simpa only [sub_sub_cancel] using h)
    · exact Or.inl h
  have rr : R m m' := Or.inr (by simpa only [sub_self] using zero)
  have mono : ∀ {x y x' y'}, R x x' → R y y' → (x ≤ y ↔ x' ≤ y') :=
    liftOrder ord
  have imem {x y} (h : R x y) : inside k L U x ↔ inside k L' U' y := by
    constructor
    · rintro ⟨i,ik,ll,uu⟩
      exact ⟨i,ik,(mono (Or.inl (lo i ik).1) h).mp ll,(mono h (Or.inl (hi i ik).1)).mp uu⟩
    · rintro ⟨i,ik,ll,uu⟩
      exact ⟨i,ik,(mono (Or.inl (lo i ik).1) h).mpr ll,(mono h (Or.inl (hi i ik).1)).mpr uu⟩
  have gp {x y} (h : R x y) : good k L U m x ↔ good k L' U' m' y := by
    unfold good
    rw [mono (Or.inl one) h,lt_iff_not_ge,mono (flip h) h,not_le,imem h,imem (flip h)]
  have right (i) (ik : i ≤ k) :
      R (m-U i) (m'-U' i) ∧ R (m-U i+1) (m'-U' i+1) := by
    have t : R (U i-1) (U' i-1) := Or.inl (hi i ik).2.1
    exact ⟨flip (Or.inl (hi i ik).1), by rw [show m-U i+1 = m-(U i-1) by omega, show m'-U' i+1 = m'-(U' i-1) by omega]; exact flip t⟩
  have uniq : (∃! x, good k L U m x) ↔ ∃! y, good k L' U' m' y := by
    rw [marked (D := fun x => ∃ y, R x y)
      ⟨⟨1,Or.inl one⟩,⟨2,Or.inl two⟩⟩
      (fun i h => ⟨⟨_,Or.inl (lo i h).1⟩,⟨_,Or.inl (lo i h).2⟩⟩)
      (fun i h => ⟨⟨_,(right i h).1⟩,⟨_,(right i h).2⟩⟩),
      marked (D := fun y => ∃ x, R x y)
      ⟨⟨1,Or.inl one⟩,⟨2,Or.inl two⟩⟩
      (fun i h => ⟨⟨_,Or.inl (lo i h).1⟩,⟨_,Or.inl (lo i h).2⟩⟩)
      (fun i h => ⟨⟨_,(right i h).1⟩,⟨_,(right i h).2⟩⟩)]
    exact ⟨pushUnique mono gp,pushUnique (R := fun y x => R x y)
      (fun a b => (mono a b).symm) (fun a => (gp a).symm)⟩
  have h₁ := mono (Or.inl one) rr
  have h₂ := mono rr (Or.inl one)
  have h₃ := mono (Or.inl par) rr
  have h₄ := mono rr (Or.inl par)
  have htest := test (h₁.mp pos) ((mono rr (Or.inl (hi k le_rfl).2.2)).mp cap)
  unfold ruleAt at htest ⊢
  rw [imem rr,uniq,htest,show (m = 1 ↔ m' = 1) by omega, show (m = n ↔ m' = n') by omega, show (n < m ↔ n' < m') by omega]



private def anchors (k : ℕ) (a b c d : ℕ → ℤ) : Finset (ℤ × ℤ) :=
  { (0,0), (0,1), (1,0) } ∪
    (Finset.range (k+1)).image (fun i => (a i,b i)) ∪
    (Finset.range (k+1)).image (fun i => (c i,d i))

private noncomputable def marks (A : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  A.biUnion fun p => (Finset.Icc (-1 : ℤ) 1).image fun j => (p.1,p.2+j)

private def atN (n : ℤ) (p : ℤ × ℤ) : ℤ := p.1*n + p.2

private lemma large {B n n' : ℤ} (_hb : 1 ≤ B)
    (hn : n = n' ∨ 4*B+2 ≤ n ∧ 4*B+2 ≤ n')
    {p q : ℤ} (l : -4*B-1 ≤ q) (r : q ≤ 4*B+1) :
    (0 ≤ p*n + q ↔ 0 ≤ p*n' + q) := by
  rcases hn with rfl|⟨nn,nn'⟩
  · rfl
  rcases lt_trichotomy p 0 with h|h|h
  · have h₁ := mul_le_mul_of_nonneg_right (show p ≤ -1 by omega) (show 0 ≤ n by omega)
    have h₂ := mul_le_mul_of_nonneg_right (show p ≤ -1 by omega) (show 0 ≤ n' by omega)
    omega
  · simp only [h,zero_mul]
  · have h₁ := mul_le_mul_of_nonneg_right (show 1 ≤ p by omega) (show 0 ≤ n by omega)
    have h₂ := mul_le_mul_of_nonneg_right (show 1 ≤ p by omega) (show 0 ≤ n' by omega)
    omega

private theorem sample {D : Finset (ℤ × ℤ)} {B n n' m : ℤ}
    (hb : 1 ≤ B) (bound : ∀ p ∈ D, -B ≤ p.2 ∧ p.2 ≤ B)
    (hn : n = n' ∨ 4*B+2 ≤ n ∧ 4*B+2 ≤ n')
    (hz : (0,0) ∈ D) (hm : 1 ≤ m) :
    ∃ p ∈ D, ∃ q ∈ D, ∃ t : ℤ, (t = 0 ∨ t = 1) ∧
      let m' := atN n' p + atN n' q + t
      ∀ r ∈ D, ∀ s ∈ D,
        (atN n r ≤ atN n s ↔ atN n' r ≤ atN n' s) ∧
        (atN n r + atN n s ≤ m ↔ atN n' r + atN n' s ≤ m') ∧
        (m ≤ atN n r + atN n s ↔ m' ≤ atN n' r + atN n' s) := by
  classical
  let pairs := (D ×ˢ D).filter fun w => atN n w.1 + atN n w.2 ≤ m
  have existsPair : pairs.Nonempty := by
    exact ⟨((0,0),(0,0)),Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hz,hz⟩,by simp [atN]; omega⟩⟩
  obtain ⟨⟨p,q⟩,hpq,hmax⟩ := Finset.exists_max_image pairs
    (fun w => atN n w.1 + atN n w.2) existsPair
  obtain ⟨hpq,le⟩ := Finset.mem_filter.mp hpq
  obtain ⟨hp,hq⟩ := Finset.mem_product.mp hpq
  change atN n p + atN n q ≤ m at le
  let t : ℤ := if atN n p + atN n q = m then 0 else 1
  have ht : t = 0 ∨ t = 1 := by unfold t; split <;> simp
  refine ⟨p,hp,q,hq,t,ht,?_⟩
  intro m' r hr s hs
  have bp : -B ≤ p.2 ∧ p.2 ≤ B := bound _ hp
  have bq : -B ≤ q.2 ∧ q.2 ≤ B := bound _ hq
  have br := bound _ hr
  have bs := bound _ hs
  have test : atN n r + atN n s ≤ m → atN n r + atN n s ≤ atN n p + atN n q :=
    fun h => hmax (r,s) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hr,hs⟩,h⟩)
  have e₀ : atN n r ≤ atN n s ↔ atN n' r ≤ atN n' s := by
    have h := large hb hn (p := s.1-r.1) (q := s.2-r.2) (by omega) (by omega)
    simp only [sub_mul] at h
    unfold atN
    omega
  have e₁ : atN n r + atN n s ≤ atN n p + atN n q + t ↔
      atN n' r + atN n' s ≤ m' := by
    have h := large hb hn (p := p.1+q.1-r.1-s.1) (q := p.2+q.2+t-r.2-s.2)
      (by omega) (by omega)
    simp only [sub_mul,add_mul] at h
    dsimp [m',atN]
    omega
  have e₂ : atN n p + atN n q + t ≤ atN n r + atN n s ↔
      m' ≤ atN n' r + atN n' s := by
    have h := large hb hn (p := r.1+s.1-p.1-q.1) (q := r.2+s.2-p.2-q.2-t)
      (by omega) (by omega)
    simp only [sub_mul,add_mul] at h
    dsimp [m',atN]
    omega
  refine ⟨e₀,?_,?_⟩
  · rw [← e₁]
    dsimp [t]
    split <;> omega
  · rw [← e₂]
    dsimp [t]
    split <;> omega




private theorem sweep {k : ℕ} {a b c d : ℕ → ℤ}
    (cert : let D := marks (anchors k a b c d)
            let B : ℤ := (D.sup fun p => p.2.natAbs : ℕ) + (1:ℤ)
            ∀ n : ℤ, 4 ≤ n → n ≤ 4*B+2 →
            ∀ p ∈ D, ∀ q ∈ D, ∀ t : ℤ, (t = 0 ∨ t = 1) →
            let m := atN n p + atN n q + t
            1 ≤ m → m ≤ c k*n + d k + 1 →
            ruleAt k (fun i => a i*n+b i) (fun i => c i*n+d i) n m)
    {n m : ℤ} (hn : 4 ≤ n) (pos : 1 ≤ m) (cap : m ≤ c k*n+d k+1) :
    ruleAt k (fun i => a i*n+b i) (fun i => c i*n+d i) n m := by
  let A := anchors k a b c d
  let D := marks A
  let B : ℤ := (D.sup fun p => p.2.natAbs : ℕ) + (1:ℤ)
  have bp : 1 ≤ B := by dsimp [B]; omega
  let r := min n (4*B+2)
  have bd (p) (hp : p ∈ D) : -B ≤ p.2 ∧ p.2 ≤ B := by
    have h : p.2.natAbs ≤ D.sup (fun q => q.2.natAbs) := Finset.le_sup
      (f := fun q : ℤ × ℤ => q.2.natAbs) hp
    dsimp only [B]
    omega
  have largeN : n = r ∨ 4*B+2 ≤ n ∧ 4*B+2 ≤ r := by dsimp [r]; omega
  have mark {p : ℤ × ℤ} (h : p ∈ A) (j : ℤ) (l : -1 ≤ j) (u : j ≤ 1) :
      (p.1,p.2+j) ∈ D :=
    Finset.mem_biUnion.mpr ⟨p,h,Finset.mem_image.mpr ⟨j,Finset.mem_Icc.mpr ⟨l,u⟩,rfl⟩⟩
  have zero : (0,0) ∈ D := by
    simpa using mark (p := (0,0)) (by simp [A,anchors]) 0 (by omega) (by omega)
  obtain ⟨p,hp,q,hq,t,ht,H⟩ := sample bp bd largeN zero pos
  let m' := atN r p + atN r q + t
  let R := fun x y => ∃ s ∈ D, atN n s = x ∧ atN r s = y
  have place {p : ℤ × ℤ} (h : p ∈ A) (j : ℤ) (l : -1 ≤ j) (u : j ≤ 1) :
      R (p.1*n+p.2+j) (p.1*r+p.2+j) :=
    ⟨_,mark h j l u,by simp [atN,add_assoc],by simp [atN,add_assoc]⟩
  have base (i) (ik : i ≤ k) : (a i,b i) ∈ A ∧ (c i,d i) ∈ A := by
    have h : i ∈ Finset.range (k+1) := Finset.mem_range.mpr (by omega)
    exact ⟨Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
      (Or.inr (Finset.mem_image.mpr ⟨i,h,rfl⟩)))),
      Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨i,h,rfl⟩))⟩
  refine transfer (D := R) (m' := m') (n' := r)
    (L' := fun i => a i*r+b i) (U' := fun i => c i*r+d i)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ pos cap (cert r (by dsimp [r]; omega) (min_le_right _ _) p hp q hq t ht)
  · rintro _ _ _ _ ⟨v,hv,rfl,rfl⟩ ⟨w,hw,rfl,rfl⟩
    exact H v hv w hw
  · exact ⟨_,zero,by simp [atN],by simp [atN]⟩
  · simpa using place (p := (0,1)) (by simp [A,anchors]) 0 (by omega) (by omega)
  · simpa only [zero_mul,zero_add,show (1:ℤ)+1 = 2 by norm_num] using
      place (p := (0,1)) (by simp [A,anchors]) 1 (by omega) (by omega)
  · simpa using place (p := (1,0)) (by simp [A,anchors]) 0 (by omega) (by omega)
  · intro i ik
    exact ⟨by simpa using place (base i ik).1 0 (by omega) (by omega),
      place (base i ik).1 1 (by omega) (by omega)⟩
  · intro i ik
    exact ⟨by simpa using place (base i ik).2 0 (by omega) (by omega),
      by simpa [sub_eq_add_neg] using place (base i ik).2 (-1) le_rfl (by omega),
      place (base i ik).2 1 (by omega) (by omega)⟩



private theorem cardUnique {α : Type} (P : α → Prop) :
    {x | P x}.ncard = 1 ↔ ∃! x, P x := by
  rw [Set.ncard_eq_one]
  constructor
  · rintro ⟨x,h⟩
    have hh (y) : P y ↔ y = x := Set.ext_iff.mp h y
    exact ⟨x,(hh x).mpr rfl,fun y => (hh y).mp⟩
  · rintro ⟨x,h,q⟩
    exact ⟨x,Set.ext fun y => ⟨q y,fun e => (show y = x from e).symm ▸ h⟩⟩

private theorem decode {k : ℕ} {L U : ℕ → ℤ} {m : ℕ} {T : Set ℕ}
    (pos : ∀ x ∈ T, 0 < x)
    (ih : ∀ x : ℕ, 0 < x → x < m → (x ∈ T ↔ inside k L U x)) :
    {p : ℕ × ℕ | p.1 ∈ T ∧ p.2 ∈ T ∧ p.1 < p.2 ∧ p.1 + p.2 = m}.ncard = 1 ↔
    ∃! x, good k L U m x := by
  let P : ℕ × ℕ → Prop := fun p => p.1 ∈ T ∧ p.2 ∈ T ∧ p.1 < p.2 ∧ p.1+p.2=m
  have forward (p) (h : P p) : good k L U m p.1 := by
    obtain ⟨hx,hy,hlt,he⟩ := h
    have hp := pos _ hx
    have hq := pos _ hy
    have e : (m:ℤ)-p.1 = (p.2:ℤ) := by omega
    unfold good
    rw [e]
    exact ⟨by omega,by omega,(ih _ hp (by omega)).mp hx,(ih _ hq (by omega)).mp hy⟩
  have backward (x) (h : good k L U m x) : ∃ p, P p ∧ (p.1:ℤ) = x := by
    obtain ⟨hx,hy,l,r⟩ := h
    have e : (x.toNat:ℤ) = x := by omega
    have e' : (((m:ℤ)-x).toNat:ℤ) = m-x := by omega
    refine ⟨(x.toNat,((m:ℤ)-x).toNat),?_,e⟩
    dsimp [P]
    exact ⟨(ih _ (by omega) (by omega)).mpr (by rwa [e]),
      (ih _ (by omega) (by omega)).mpr (by rwa [e']),by omega,by omega⟩
  rw [cardUnique]
  change (∃! p, P p) ↔ _
  constructor
  · rintro ⟨p,hp,u⟩
    refine ⟨p.1,forward p hp,?_⟩
    intro x h
    obtain ⟨q,hq,rfl⟩ := backward x h
    rw [u q hq]
  · rintro ⟨x,hx,u⟩
    obtain ⟨p,hp,rfl⟩ := backward x hx
    refine ⟨p,hp,fun q hq => ?_⟩
    have he := u _ (forward q hq)
    have ep := hp.2.2.2
    have eq := hq.2.2.2
    exact Prod.ext (by omega) (by omega)

private theorem reconstruct {k n : ℕ} {T : Set ℕ} (ht : IsUlam n T) (hn : 3 < n)
    {L U : ℕ → ℤ} (h : ∀ m : ℤ, 1 ≤ m → m ≤ U k+1 → ruleAt k L U n m)
    (m : ℤ) (pos : 1 ≤ m) (cap : m ≤ U k+1) :
    (∃ u ∈ T, (u:ℤ) = m) ↔ inside k L U m := by
  have tpos (x) (hx : x ∈ T) : 0 < x := by
    rcases ht.2.2.1 x hx with e|e <;> omega
  have aux (x : ℕ) : 0 < x → (x:ℤ) ≤ U k+1 → (x ∈ T ↔ inside k L U x) := by
    induction x using Nat.strong_induction_on with
    | h x ih =>
      intro hx ux
      rw [show inside k L U x ↔ _ from h x (by omega) ux]
      by_cases lt : n < x
      · rw [ht.2.2.2 _ lt,decode (k := k) (L := L) (U := U) tpos
          (fun y hy yx => ih y yx hy (by omega))]
        simp only [show (x:ℤ) ≠ 1 by omega, show (x:ℤ) ≠ n by omega,
          show (n:ℤ) < x by omega, false_or,true_and]
      · constructor
        · intro htx
          rcases ht.2.2.1 _ htx with e|e
          · exact Or.inl (by omega)
          · exact Or.inr (Or.inl (by omega))
        · rintro (e|e|⟨e,_⟩)
          · rw [show x = 1 by omega]
            exact ht.1
          · rw [show x = n by omega]
            exact ht.2.1
          · omega
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact (aux u (tpos _ hu) cap).mp hu
  · intro hm
    have e : (m.toNat:ℤ) = m := by omega
    exact ⟨m.toNat,(aux _ (by omega) (by omega)).mpr (by rwa [e]),e⟩


/-- Coverage of the two seeds and the interval interiors by pair sums. -/
def H1 : Prop :=
  ∀ (S : Set (ℤ × ℤ)) (a b c d : ℕ → ℤ), IsUX S → IsStd S a b c d →
  ∀ k : ℕ,
  let A : Finset (ℤ × ℤ) := { (0,0), (0,1), (1,0) } ∪
    (Finset.range (k+1)).image (fun i => (a i,b i)) ∪
    (Finset.range (k+1)).image (fun i => (c i,d i))
  let D := A.biUnion fun p => (Finset.Icc (-1 : ℤ) 1).image fun j => (p.1,p.2+j)
  let B : ℤ := (D.sup fun p => p.2.natAbs : ℕ) + (1:ℤ)
  ∀ n : ℤ, 4 ≤ n → n ≤ 4*B+2 →
  ∀ p ∈ D, ∀ q ∈ D, ∀ t : ℤ, (t = 0 ∨ t = 1) →
  let m := p.1*n+p.2 + (q.1*n+q.2) + t
  let I := fun x : ℤ => ∃ i ≤ k, a i*n+b i ≤ x ∧ x ≤ c i*n+d i
  let P := fun x : ℤ => 1 ≤ x ∧ x < m-x ∧ I x ∧ I (m-x)
  1 ≤ m → m ≤ c k*n+d k+1 →
  ((m = 1 ∨ m = n) → I m) ∧ (I m → m = 1 ∨ m = n ∨ n < m ∧ ∃ x, P x)

/-- No two distinct pairs can hit an included non-seed position. -/
def H2 : Prop :=
  ∀ (S : Set (ℤ × ℤ)) (a b c d : ℕ → ℤ), IsUX S → IsStd S a b c d →
  ∀ k : ℕ,
  let A : Finset (ℤ × ℤ) := { (0,0), (0,1), (1,0) } ∪
    (Finset.range (k+1)).image (fun i => (a i,b i)) ∪
    (Finset.range (k+1)).image (fun i => (c i,d i))
  let D := A.biUnion fun p => (Finset.Icc (-1 : ℤ) 1).image fun j => (p.1,p.2+j)
  let B : ℤ := (D.sup fun p => p.2.natAbs : ℕ) + (1:ℤ)
  ∀ n : ℤ, 4 ≤ n → n ≤ 4*B+2 →
  ∀ p ∈ D, ∀ q ∈ D, ∀ t : ℤ, (t = 0 ∨ t = 1) →
  let m := p.1*n+p.2 + (q.1*n+q.2) + t
  let I := fun x : ℤ => ∃ i ≤ k, a i*n+b i ≤ x ∧ x ≤ c i*n+d i
  let P := fun x : ℤ => 1 ≤ x ∧ x < m-x ∧ I x ∧ I (m-x)
  1 ≤ m → m ≤ c k*n+d k+1 →
  n < m → I m → ∀ x y, P x → P y → x = y

/-- Outside the intervals every representation has a competitor. -/
def H3 : Prop :=
  ∀ (S : Set (ℤ × ℤ)) (a b c d : ℕ → ℤ), IsUX S → IsStd S a b c d →
  ∀ k : ℕ,
  let A : Finset (ℤ × ℤ) := { (0,0), (0,1), (1,0) } ∪
    (Finset.range (k+1)).image (fun i => (a i,b i)) ∪
    (Finset.range (k+1)).image (fun i => (c i,d i))
  let D := A.biUnion fun p => (Finset.Icc (-1 : ℤ) 1).image fun j => (p.1,p.2+j)
  let B : ℤ := (D.sup fun p => p.2.natAbs : ℕ) + (1:ℤ)
  ∀ n : ℤ, 4 ≤ n → n ≤ 4*B+2 →
  ∀ p ∈ D, ∀ q ∈ D, ∀ t : ℤ, (t = 0 ∨ t = 1) →
  let m := p.1*n+p.2 + (q.1*n+q.2) + t
  let I := fun x : ℤ => ∃ i ≤ k, a i*n+b i ≤ x ∧ x ≤ c i*n+d i
  let P := fun x : ℤ => 1 ≤ x ∧ x < m-x ∧ I x ∧ I (m-x)
  1 ≤ m → m ≤ c k*n+d k+1 →
  n < m → ¬ I m → ∀ x, P x → ∃ y, P y ∧ y ≠ x

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a349463.main := by
  intro cov pack gaps S a b c d hs hstd T ht k n hn m hm cap
  refine reconstruct (k := k) (L := fun i => a i*n+b i) (U := fun i => c i*n+d i)
    (ht n (by omega)) hn (fun w h1 h2 => sweep (a := a) (b := b) (c := c) (d := d)
      (k := k) ?_ (by omega) h1 h2) m hm cap
  intro D B r hr rup p hp q hq t hτ u low up
  obtain ⟨seed,hit⟩ := cov S a b c d hs hstd k r hr rup p hp q hq t hτ low up
  have alone := pack S a b c d hs hstd k r hr rup p hp q hq t hτ low up
  have extra := gaps S a b c d hs hstd k r hr rup p hp q hq t hτ low up
  constructor
  · intro h
    rcases hit h with z|z|⟨lt,x,hx⟩
    · exact Or.inl z
    · exact Or.inr (Or.inl z)
    exact Or.inr (Or.inr ⟨lt,x,hx,fun y hy => alone lt h y x hy hx⟩)
  · rintro (z|z|⟨lt,x,hx,only⟩)
    · exact seed (Or.inl z)
    · exact seed (Or.inr z)
    by_contra notin
    obtain ⟨y,hy,ne⟩ := extra lt notin x hx
    exact ne (only y hy)

end OMA.R_oeis_a349463_R1
