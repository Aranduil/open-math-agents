import OMAReductions.R_oeis_a401735_R3_H2_R1

-- Reduction oeis-a401735.R3.H2.R1.H1.R1
-- Credit: @Dirac-sea1
-- Source: https://oeis.org/A401735 (Alper Ferudun)

namespace OMA.R_oeis_a401735_R3_H2_R1_H1_R1

open OMA.S_oeis_a401735
open OMA.R_oeis_a401735_R3 (mex_witness mex_free T_symm)

/-!
# A graph test one layer below the positive-gap question

The original cut and the absence of a column alignment requirement are
due to @MonMothma1ABY. The array is from Alper Ferudun's A401735, with
Lean statement by @max-otc. This uses the mex and symmetry lemmas of
@billylubanski in R3. Neither open condition below uses an exact value
of the top colour, nor does either assume a bound on a prefix.

Write m = k+1. Keep only S, the positions surviving the colours below k.
For a relation R, tip R consists of sites in S with three earlier corners
in R. A site of A = S minus tip S must take colour k. On the loop
vertices of S, take the greedy independent set I in the graph with
edges A, in increasing vertex order. Predict that the selected loops
take k. Use these predictions only as far as they can be justified.

* L uses the selected loops and the certain strict sites A.
* H uses the other loops of S and strict tips with three earlier sites in L.
* U uses all strict predecessors in S but accepts a loop predecessor
  only if its vertex was selected.

While the loop predictions stand, H gives a lower bound and U an upper
bound on strict sites surviving k. A square in H then contradicts a cap
of m. The first test compares progressions from U with such squares.
The second test protects the loop predictions. No arithmetic progression
enters this second test. A failure of a test alone would not refute the
registered step.

The lemma gapPatterns shows why the time of appearance matters. Any
finite list of arithmetic progressions has simultaneous hits among the
gaps at each exact colour, at a positive index bounded independently of
the starting values and positive steps.
The theorem crossing_iff gives an exact comparison for the true layer,
with all boundary conventions intact. The theorem band controls even
larger entries before its first progression. The two proposed tests
give sufficient conditions on the preceding layer.
-/

/-- Sample the array on finitely many translated and dilated grids.
There is a uniformly small pair of indices where every sample survives
the colours below m. The bound depends on the number of grids and m,
independently of their offsets and positive integer dilations.
Use Hales–Jewett with a vector of clipped entries as the colour. -/
theorem grids (m : ℕ) (J : Type) [Finite J] :
    ∃ w : ℕ, ∀ T, IsT T → ∀ f g q : J → ℕ, (∀ j, 0 < q j) →
      ∃ x y, x ≤ w ∧ y ≤ w ∧ ∀ j, m ≤ T (f j+q j*x) (g j+q j*y) := by
  classical
  obtain ⟨ι, inst, hj⟩ := Combinatorics.Line.exists_mono_in_high_dimension
    (Fin 2 × Fin 2) (J → Fin (m+1))
  let w := Fintype.card ι
  refine ⟨w, fun T hT f g q hq => ?_⟩
  let sumBit := fun (f : Fin 2 × Fin 2 → Fin 2) (v : ι → Fin 2 × Fin 2) =>
    ∑ i, (f (v i)).val
  have small (f : Fin 2 × Fin 2 → Fin 2) (v : ι → Fin 2 × Fin 2) : sumBit f v ≤ w := by
    calc
      _ ≤ ∑ _ : ι, 1 := Finset.sum_le_sum fun i _ => Nat.le_of_lt_succ (f (v i)).isLt
      _ = w := by simp [w]
  let C := fun v (j : J) =>
    (⟨min m (T (f j+q j*sumBit Prod.fst v) (g j+q j*sumBit Prod.snd v)),
      Nat.lt_succ_of_le (min_le_left _ _)⟩ : Fin (m+1))
  obtain ⟨l,c,hl⟩ := hj C
  let d := ∑ i, if l.idxFun i = none then (1:ℕ) else 0
  have hd : 1 ≤ d := by
    obtain ⟨i,h⟩ := l.proper
    calc
      1 = (if l.idxFun i = none then (1:ℕ) else 0) := by simp [h]
      _ ≤ d := Finset.single_le_sum (f := fun j => if l.idxFun j = none then (1:ℕ) else 0)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have shift (f : Fin 2 × Fin 2 → Fin 2) (fz : f (0,0) = 0) (v : Fin 2 × Fin 2) :
      sumBit f (l v) = sumBit f (l (0,0)) + d*(f v).val := by
    unfold sumBit d
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    cases h : l.idxFun i <;> simp [h, fz]
  let x := sumBit Prod.fst (l (0,0))
  let y := sumBit Prod.snd (l (0,0))
  refine ⟨x,y,small _ _,small _ _,?_⟩
  intro j
  let e := (c j).val
  let a := f j+q j*x
  let b := g j+q j*y
  let t := q j*d
  have ht : 0 < t := Nat.mul_pos (hq j) hd
  have grid (u v : Fin 2) :
      min m (T (a+t*u.val) (b+t*v.val)) = e := by
    have h := congrArg (fun z => (z j).val) (hl (u,v))
    change min m (T (f j+q j*sumBit Prod.fst (l (u,v)))
      (g j+q j*sumBit Prod.snd (l (u,v)))) = e at h
    rw [shift Prod.fst rfl,shift Prod.snd rfl, Nat.mul_add, Nat.mul_add,
      ← Nat.add_assoc, ← Nat.add_assoc (g j), ← Nat.mul_assoc, ← Nat.mul_assoc] at h
    exact h
  change m ≤ T a b
  have h00 : min m (T a b) = e := by simpa using grid 0 0
  by_contra! lt
  have he : e < m := by omega
  have same (u v : Fin 2) : T (a+t*u.val) (b+t*v.val) = e := by
    have := grid u v
    omega
  have eq : T (a+t) (b+t) = e := by simpa using same 1 1
  apply mex_free hT (a+t) (b+t)
  rw [eq]
  exact ⟨t,ht,by omega,by simpa using same 0 1,by simpa using same 1 0,
    by simpa using same 0 0⟩

/-- The unit-dilation case with an arbitrary starting point. -/
theorem translated (m : ℕ) (J : Type) [Finite J] :
    ∃ w : ℕ, ∀ T, IsT T → ∀ (a b : ℕ) (f g : J → ℕ), ∃ x y,
      a ≤ x ∧ x ≤ a+w ∧ b ≤ y ∧ y ≤ b+w ∧
      ∀ j, m ≤ T (x+f j) (y+g j) := by
  obtain ⟨w,h⟩ := grids m J
  refine ⟨w,fun T hT a b f g => ?_⟩
  obtain ⟨x,y,l,r,all⟩ :=
    h T hT (fun i => a+f i) (fun i => b+g i) (fun _ => 1) (fun _ => Nat.one_pos)
  refine ⟨a+x,b+y,by omega,by omega,by omega,by omega,?_⟩
  intro i
  simpa only [one_mul, Nat.add_right_comm a (f i) x, Nat.add_right_comm b (g i) y] using all i

/-- Every sufficiently large window contains a full, unscaled square
patch of the prescribed size surviving the colours below m. -/
theorem patches (m r : ℕ) :
    ∃ w : ℕ, ∀ T, IsT T → ∀ a b : ℕ, ∃ x y,
      a ≤ x ∧ x ≤ a+w ∧ b ≤ y ∧ y ≤ b+w ∧
      ∀ i j : ℕ, i ≤ r → j ≤ r → m ≤ T (x+i) (y+j) := by
  obtain ⟨w,h⟩ := translated m (Fin (r+1) × Fin (r+1))
  refine ⟨w,fun T hT a b => ?_⟩
  obtain ⟨x,y,l,u,v,z,all⟩ :=
    h T hT a b (fun p => p.1.val) (fun p => p.2.val)
  exact ⟨x,y,l,u,v,z,fun i j hi hj =>
    all (⟨i,Nat.lt_succ_of_le hi⟩,⟨j,Nat.lt_succ_of_le hj⟩)⟩

/-- Simultaneous hits at the exact colour m. For any given number
of affine progressions, all have a positive gap at the same bounded
index p. This bound is uniform in every start and every positive step.
The smaller coordinates are bounded in units of the individual steps. -/
theorem gapPatterns (m : ℕ) (J : Type) [Finite J] :
    ∃ w : ℕ, ∀ T, IsT T → ∀ s q : J → ℕ, (∀ j, 0 < q j) →
      ∃ p : ℕ, 0 < p ∧ p ≤ 2*w+1 ∧
        ∀ j, ∃ b ≤ q j*w, T (b+(s j+q j*p)) b = m := by
  obtain ⟨w,h⟩ := grids m J
  refine ⟨w,fun T hT s q hq => ?_⟩
  obtain ⟨x,y,hx,hy,box⟩ :=
    h T hT (fun i => s i+q i*(w+1)) (fun _ => 0) q hq
  let p := w+1+x-y
  refine ⟨p,by unfold p; omega,by unfold p; omega,?_⟩
  intro j
  have H : y+p = w+1+x := by unfold p; omega
  have id : s j+q j*(w+1)+q j*x = q j*y+(s j+q j*p) := by
    rw [show q j*y+(s j+q j*p) = s j+q j*(y+p) by ring, H]
    ring
  have lo : m ≤ T (q j*y+(s j+q j*p)) (q j*y) := by
    simpa only [Nat.zero_add,id] using box j
  have small := Nat.mul_le_mul_left (q j) hy
  rcases lo.eq_or_lt with e|gt
  · exact ⟨q j*y,small,e.symm⟩
  obtain ⟨d,hd,hd',_,_,e⟩ := mex_witness hT gt
  refine ⟨q j*y-d,by omega,?_⟩
  rwa [show q j*y-d+(s j+q j*p) = q j*y+(s j+q j*p)-d by omega]

/-- In particular, every sufficiently long progression of positive step
contains r+1 successive terms that are all gaps of colour m. -/
theorem intervals (m r : ℕ) :
    ∃ w : ℕ, ∀ T, IsT T → ∀ s q : ℕ, 0 < q → ∃ p : ℕ, 0 < p ∧ p ≤ 2*w+1 ∧
      ∀ i ≤ r, ∃ b ≤ q*w, T (b+(s+q*(p+i))) b = m := by
  obtain ⟨w,h⟩ := gapPatterns m (Fin (r+1))
  refine ⟨w,fun T hT s q hq => ?_⟩
  obtain ⟨p,lo,hi,all⟩ := h T hT (fun j => s+q*j.val) (fun _ => q) (fun _ => hq)
  refine ⟨p,lo,hi,fun i e => ?_⟩
  have a := all ⟨i,Nat.lt_succ_of_le e⟩
  rwa [show s+q*(p+i) = s+q*i+q*p by ring]

/-- There are actual three-corner witnesses far below the diagonal.
The factor three leaves room for another predecessor triple there. -/
theorem far (m : ℕ) :
    ∃ w : ℕ, ∀ T, IsT T → ∀ s : ℕ, ∃ x y d : ℕ,
      s+3*w < x ∧ x ≤ s+4*w+1 ∧ y ≤ w ∧ 1 ≤ d ∧ d ≤ y ∧
      m < T x y ∧ T (x-d) y = m ∧ T x (y-d) = m ∧ T (x-d) (y-d) = m := by
  obtain ⟨w,h⟩ := patches (m+1) 0
  refine ⟨w,fun T hT s => ?_⟩
  obtain ⟨x,y,hx,hx',_,hy,hg⟩ := h T hT (s+3*w+1) 0
  have gt : m < T x y := hg 0 0 le_rfl le_rfl
  obtain ⟨d,hd,hd',a,b,c⟩ := mex_witness hT gt
  exact ⟨x,y,d,by omega,by omega,by omega,hd,by omega,gt,a,b,c⟩

/-- Vertical moves alone give a bound on every entry. -/
theorem rowBound {T} (hT : IsT T) (a b : ℕ) : T a b ≤ b := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    by_contra! gt
    obtain ⟨d,hd,hd',_,e,_⟩ := mex_witness hT gt
    have := ih (b-d) (by omega)
    omega

/-- There is no cap on T in this assertion. Before the first progression
at level m, a strict site at least j levels higher has an exact-m site in
the same column with gap at least 2^j times as large. This includes the
next site after the prefix when that site lies strictly below the diagonal. -/
theorem band {T} (hT : IsT T) (m n s : ℕ) :
    let before := fun a b : ℕ => b < a ∧ (a < n ∨ a = n ∧ b < s)
    let G := fun g => ∃ a b, before a b ∧ T a b = m ∧ a-b = g
    (∀ p q r : ℕ, 0 < p → p < q → p+r = 2*q → G p → G q → G r → False) →
    ∀ j x y, y < x → (x < n ∨ x = n ∧ y ≤ s) →
      m + j ≤ T x y → ∃ z ≤ y, T x z = m ∧
        2^j * (x-y) ≤ x-z ∧ m + 2^j * (x-y) ≤ x := by
  intro before G avoid
  have lift {a b} (mem : before a b) (h : m ≤ T a b) : G (a-b) := by
    rcases h.eq_or_lt with e|gt
    · exact ⟨a,b,mem,e.symm,rfl⟩
    obtain ⟨d,hd,hd',_,_,e⟩ := mex_witness hT gt
    dsimp only [before] at mem
    exact ⟨a-d,b-d,⟨by omega, .inl (by omega)⟩,e,by omega⟩
  intro j
  induction j with
  | zero =>
    intro x y hy _ h
    have base : ∃ z ≤ y, T x z = m := by
      rcases (show m ≤ T x y by omega).eq_or_lt with e|gt
      · exact ⟨y,le_rfl,e.symm⟩
      obtain ⟨d,_,_,_,e,_⟩ := mex_witness hT gt
      exact ⟨y-d,Nat.sub_le _ _,e⟩
    obtain ⟨z,le,e⟩ := base
    have := rowBound hT x z
    exact ⟨z,le,e,by simp only [pow_zero,one_mul]; omega,by simp only [pow_zero,one_mul]; omega⟩
  | succ j ih =>
    intro x y hy hp h
    obtain ⟨d,hd,hd',u,v,w⟩ := mex_witness hT (show m+j < T x y by omega)
    have wide : x-y ≤ d := by
      by_contra! lt
      have a := lift (a:=x-d) (b:=y) ⟨by omega,.inl (by omega)⟩ (by omega)
      have b := lift (a:=x-d) (b:=y-d) ⟨by omega,.inl (by omega)⟩ (by omega)
      have c := lift (a:=x) (b:=y-d) ⟨by omega,by omega⟩ (by omega)
      exact avoid _ _ _ (by omega) (by omega) (by omega) a b c
    obtain ⟨z,le,e,span,bound⟩ := ih x (y-d) (by omega) (by omega) v.ge
    have growth : 2^(j+1) * (x-y) ≤ 2^j * (x-(y-d)) := by
      rw [pow_succ,Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (by omega)
    exact ⟨z,by omega,e,growth.trans span,(Nat.add_le_add_left growth m).trans bound⟩

/-- An exact equivalent of the registered step. For each m, in the single
unlabelled layer S = {T ≥ m} find a square crossing or touching the
diagonal, with no earlier positive-gap progression. Even when its last
corner is strictly below the diagonal, the cut excludes exactly that
corner and later sites. The bound B may be chosen uniformly in T. -/
theorem crossing_iff : OMA.R_oeis_a401735_R3_H2_R1.H1 ↔
    ∀ m : ℕ, 11 ≤ m → ∃ B : ℕ, ∀ T, IsT T →
      let S := fun a b => m ≤ T a b
      ∃ x y d : ℕ, x ≤ B ∧ y ≤ x ∧ 1 ≤ d ∧ d ≤ y ∧ x ≤ y+d ∧
        S x y ∧ S (x-d) y ∧ S x (y-d) ∧ S (x-d) (y-d) ∧
        let G := fun g => ∃ a b, b ≤ a ∧ (a < x ∨ a = x ∧ b < y) ∧ S a b ∧ a-b = g
        ∀ p q r : ℕ, 0 < p → p < q → p+r = 2*q → G p → G q → G r → False := by
  classical
  constructor
  · intro old m hm
    obtain ⟨w,found⟩ := far m
    refine ⟨4*w+1, ?_⟩
    intro T hT S
    obtain ⟨u,v,_,hu,ub,vb,_,_,gt,_⟩ := found T hT 0
    have ex : ∃ a, ∃ b, b ≤ a ∧ m < T a b := ⟨u,v,by omega,gt⟩
    let x := Nat.find ex
    have xb : x ≤ 4*w+1 :=
      le_trans (Nat.find_min' ex (m:=u) ⟨v,by omega,gt⟩) (by omega)
    have ey : ∃ b, b ≤ x ∧ m < T x b := Nat.find_spec ex
    let y := Nat.find ey
    have hy : y ≤ x ∧ m < T x y := Nat.find_spec ey
    let P := fun a b : ℕ => b ≤ a ∧ (a < x ∨ a = x ∧ b < y)
    have cap : ∀ a b, P a b → T a b ≤ m := by
      rintro a b ⟨le, lt | ⟨rfl,lt⟩⟩ <;> apply Nat.le_of_not_lt <;> intro h
      · exact Nat.find_min ex lt ⟨b,le,h⟩
      · exact Nat.find_min ey lt ⟨le,h⟩
    have avoid := old T hT m x y hm hy.1 cap
    obtain ⟨d,hd,hd',a,b,c⟩ := mex_witness hT hy.2
    have wide : x ≤ y+d := by
      by_contra! narrow
      apply avoid (x-d-y) (x-d-(y-d)) (x-(y-d)) (by omega) (by omega) (by omega)
      · exact ⟨x-d,y,⟨by omega,.inl (by omega)⟩,a,rfl⟩
      · exact ⟨x-d,y-d,⟨by omega,.inl (by omega)⟩,c,rfl⟩
      · exact ⟨x,y-d,⟨by omega,.inr ⟨rfl,by omega⟩⟩,b,rfl⟩
    refine ⟨x,y,d,xb,hy.1,hd,by omega,wide,hy.2.le,a.ge,b.ge,c.ge,?_⟩
    intro G p q r hp hq he h₁ h₂ h₃
    have sub {g} (h : G g) : ∃ a b, P a b ∧ T a b = m ∧ a-b = g := by
      obtain ⟨i,j,le,hp,lo,e⟩ := h
      exact ⟨i,j,⟨le,hp⟩,le_antisymm (cap i j ⟨le,hp⟩) lo,e⟩
    exact avoid p q r hp hq he (sub h₁) (sub h₂) (sub h₃)
  · intro test T hT m n s hm hs P G bound p q r hp hq he a b c
    obtain ⟨_,allT⟩ := test m hm
    obtain ⟨x,y,d,_,hy,hd,lim,_,z,u,v,w,avoid⟩ := allT T hT
    have outside : ¬ P x y := by
      intro mem
      dsimp only [P] at mem
      have ez : T x y = m := le_antisymm (bound x y mem) z
      have eu : T (x-d) y = m := by
        apply le_antisymm _ u
        by_cases h : y ≤ x-d
        · exact bound _ _ ⟨h,.inl (by omega)⟩
        · rw [T_symm hT]
          exact bound _ _ ⟨by omega,.inl (by omega)⟩
      apply mex_free hT x y
      rw [ez]
      exact ⟨d,hd,by omega,eu,
        le_antisymm (bound _ _ (by dsimp only [P]; omega)) v,
        le_antisymm (bound _ _ (by dsimp only [P]; omega)) w⟩
    have sub {g} (h : G g) :
        ∃ i j, j ≤ i ∧ (i < x ∨ i = x ∧ j < y) ∧ m ≤ T i j ∧ i-j = g := by
      obtain ⟨i,j,mem,e,r⟩ := h
      dsimp only [P] at mem outside
      exact ⟨i,j,mem.1,by omega,e.ge,r⟩
    exact avoid p q r hp hq he (sub a) (sub b) (sub c)

/-- A progression among possible strict tips forces a certified
square meeting the diagonal in the same prefix. -/
def H1 : Prop :=
  ∀ T, IsT T → ∀ k : ℕ, 10 ≤ k →
    let S := fun a b => k ≤ T a b
    let tip := fun (R : ℕ → ℕ → Prop) (a b : ℕ) =>
      S a b ∧ ∃ d, 1 ≤ d ∧ d ≤ min a b ∧ R (a-d) b ∧ R a (b-d) ∧ R (a-d) (b-d)
    let A := fun a b => S a b ∧ ¬ tip S a b
    ∀ I : ℕ → Prop, (∀ a, I a ↔ S a a ∧ ∀ b < a, I b → ¬ A a b) →
      let L := fun a b => if a = b then I a else A a b
      let H := fun a b => if a = b then S a a ∧ ¬ I a else tip L a b
      let U := tip (fun a b => if a = b then I a else S a b)
      ∀ n s : ℕ, s ≤ n →
        let P := fun a b : ℕ => b ≤ a ∧ (a < n ∨ a = n ∧ b < s)
        let G := fun g => ∃ a b, P a b ∧ U a b ∧ a-b = g
        ∀ p q r : ℕ, 0 < p → p < q → p+r = 2*q → G p → G q → G r →
          ∃ x y, P x y ∧
            H x y ∧ ∃ d, 1 ≤ d ∧ d ≤ y ∧ x ≤ y+d ∧ H (x-d) y ∧ H x (y-d) ∧ H (x-d) (y-d)

/-- Before such a square, the greedy independent set remains
independent when the edges lacking a certificate of deletion are restored. -/
def H2 : Prop :=
  ∀ T, IsT T → ∀ k : ℕ, 10 ≤ k →
    let S := fun a b => k ≤ T a b
    let tip := fun (R : ℕ → ℕ → Prop) (a b : ℕ) =>
      S a b ∧ ∃ d, 1 ≤ d ∧ d ≤ min a b ∧ R (a-d) b ∧ R a (b-d) ∧ R (a-d) (b-d)
    let A := fun a b => S a b ∧ ¬ tip S a b
    ∀ I : ℕ → Prop, (∀ a, I a ↔ S a a ∧ ∀ b < a, I b → ¬ A a b) →
      let L := fun a b => if a = b then I a else A a b
      let H := fun a b => if a = b then S a a ∧ ¬ I a else tip L a b
      ∀ a b, b < a → I a → I b → S a b → ¬ tip L a b →
        ∃ x y, y ≤ x ∧ x ≤ a ∧ y < a ∧
          H x y ∧ ∃ d, 1 ≤ d ∧ d ≤ y ∧ x ≤ y+d ∧ H (x-d) y ∧ H x (y-d) ∧ H (x-d) (y-d)

theorem ordered (V : ℕ → Prop) (E : ℕ → ℕ → Prop) :
    ∃ I : ℕ → Prop, ∀ a, I a ↔ V a ∧ ∀ b < a, I b → ¬ E a b := by
  let f := fun (a : ℕ) (r : ∀ b : ℕ, b < a → Prop) =>
    V a ∧ ∀ b : ℕ, ∀ h : b < a, r b h → ¬ E a b
  let I := Nat.lt_wfRel.wf.fix (C := fun _ => Prop) f
  refine ⟨I, fun a => ?_⟩
  change Nat.lt_wfRel.wf.fix (C := fun _ => Prop) f a ↔ _
  rw [WellFounded.fix_eq]

/-- On any initial segment, adding edges leaves the ordered independent
set unchanged exactly when no new edge has two selected ends there.
Apply this with E = A and F a b = S a b ∧ ¬ tip L a b in H2. -/
theorem agreement (V I J : ℕ → Prop) (E F : ℕ → ℕ → Prop)
    (sub : ∀ a b, E a b → F a b)
    (first : ∀ a, I a ↔ V a ∧ ∀ b < a, I b → ¬ E a b)
    (second : ∀ a, J a ↔ V a ∧ ∀ b < a, J b → ¬ F a b) (n : ℕ) :
    (∀ a < n, I a ↔ J a) ↔ ∀ a < n, ∀ b < a, I a → I b → ¬ F a b := by
  constructor
  · intro same a ha b hb ia ib
    exact ((second a).mp ((same a ha).mp ia)).2 b hb ((same _ (hb.trans ha)).mp ib)
  intro no a
  induction a using Nat.strong_induction_on with
  | h a ih =>
    intro ha
    constructor
    · intro ia
      refine (second a).mpr ⟨((first a).mp ia).1, ?_⟩
      intro b hb jb
      exact no a ha b hb ia ((ih b hb (hb.trans ha)).mpr jb)
    · intro ja
      refine (first a).mpr ⟨((second a).mp ja).1, ?_⟩
      intro b hb ib e
      exact ((second a).mp ja).2 b hb ((ih b hb (hb.trans ha)).mp ib) (sub a b e)

set_option maxHeartbeats 2400000 in
theorem main : H1 → H2 → OMA.R_oeis_a401735_R3_H2_R1.H1 := by
  intro progress stability T hT m n s hm hs
  cases m with
  | zero => omega
  | succ k =>
    intro P G bound p q r hp hpq hsum gp gq gr
    have hk : 10 ≤ k := by omega
    let S := fun a b => k ≤ T a b
    let tip := fun (R : ℕ → ℕ → Prop) (a b : ℕ) =>
      S a b ∧ ∃ d, 1 ≤ d ∧ d ≤ min a b ∧ R (a-d) b ∧ R a (b-d) ∧ R (a-d) (b-d)
    let A := fun a b => S a b ∧ ¬ tip S a b
    obtain ⟨I, greedy⟩ := ordered (fun x => S x x) A
    let L := fun a b => if a = b then I a else A a b
    let H := fun a b => if a = b then S a a ∧ ¬ I a else tip L a b
    let V := fun a b => if a = b then I a else S a b
    let valid := fun t => ∀ i, i < t → (I i ↔ T i i = k)

    have bare {a b} (h : A a b) : T a b = k := by
      rcases (show k ≤ T a b from h.1).eq_or_lt with e | he
      · exact e.symm
      obtain ⟨d,hd,hd',u,v,w⟩ := mex_witness hT he
      exact False.elim (h.2 ⟨h.1,d,hd,hd',u.ge,v.ge,w.ge⟩)

    have certain {t} (ok : valid t) {a b} (ha : a ≤ t) (hb : b ≤ t)
        (hdia : a = b → a < t) (h : H a b) : k < T a b := by
      dsimp only [H] at h
      split at h
      · next e =>
          subst b
          exact lt_of_le_of_ne h.1 (fun f => h.2 ((ok a (hdia rfl)).mpr f.symm))
      · obtain ⟨lo,d,hd,hd',u,v,w⟩ := h
        have readL {i j} (hi : i = j → i < t) (l : L i j) : T i j = k := by
          dsimp only [L] at l
          split at l
          · next e => subst j; exact (ok i (hi rfl)).mp l
          · exact bare l
        apply lt_of_le_of_ne lo
        intro e
        apply mex_free hT a b
        rw [← e]
        exact ⟨d,hd,hd',readL (by omega) u,readL (by omega) v,readL (by omega) w⟩

    have noSquare {t} (ok : valid t) {x y} (hx : x ≤ t)
        (hy : y < t) (mem : P x y) (z : H x y) {d} (hd : 1 ≤ d)
        (hd' : d ≤ y) (u : H (x-d) y) (v : H x (y-d)) (w : H (x-d) (y-d)) :
        False := by
      have xy := mem.1
      have b := bound x y mem
      have bu : T (x-d) y ≤ k+1 := by
        by_cases h : y ≤ x-d
        · apply bound
          exact ⟨h, .inl (by dsimp only [P] at mem; omega)⟩
        · rw [T_symm hT]
          apply bound
          exact ⟨by omega, .inl (by dsimp only [P] at mem; omega)⟩
      have bv := bound x (y-d) (by dsimp only [P] at *; omega)
      have bw := bound (x-d) (y-d) (by dsimp only [P] at *; omega)
      have z' := certain ok hx hy.le (by omega) z
      have u' := certain ok (by omega) hy.le (by omega) u
      have v' := certain ok hx (by omega) (by omega) v
      have w' := certain ok (by omega) (by omega) (by omega) w
      exact mex_free hT x y ⟨d,hd,by omega,by omega,by omega,by omega⟩

    have diag : valid n := by
      intro a
      induction a using Nat.strong_induction_on with
      | h a ih =>
        intro ha
        have prev : valid a := fun i hi => ih i hi (hi.trans ha)
        constructor
        · intro ia
          have lo : k ≤ T a a := ((greedy a).mp ia).1
          by_contra ne
          obtain ⟨d,hd,hd',_,v,w⟩ := mex_witness hT (lt_of_le_of_ne lo (Ne.symm ne))
          have hl : a-d < a := by omega
          have ib := (prev _ hl).mpr w
          have nt : ¬ tip L a (a-d) := by
            intro tip'
            have z : H a (a-d) := by simpa only [H, if_neg hl.ne'] using tip'
            have := certain prev (le_refl a) hl.le (by omega) z
            omega
          obtain ⟨x,y,hy,hx,hy',z,t,ht,ht',_,u,v',w'⟩ :=
            stability T hT k hk I greedy a (a-d) hl ia ib v.ge nt
          exact noSquare prev hx hy' ⟨hy,.inl (hx.trans_lt ha)⟩ z ht ht' u v' w'
        · intro e
          refine (greedy a).mpr ⟨e.ge, ?_⟩
          intro b hb ib edge
          have e' := bare edge
          apply mex_free hT a a
          rw [e]
          refine ⟨a-b, by omega, by omega, ?_, ?_, ?_⟩
          · rw [show a-(a-b) = b by omega, T_symm hT]
            exact e'
          · rwa [show a-(a-b) = b by omega]
          · rw [show a-(a-b) = b by omega]
            exact (prev b hb).mp ib

    have upper {g} (pos : 0 < g) (h : G g) :
        ∃ a b, P a b ∧ tip V a b ∧ a-b = g := by
      obtain ⟨a,b,hab,t,e⟩ := h
      have ha : a ≤ n := by dsimp only [P] at hab; omega
      obtain ⟨d,hd,hd',u,v,w⟩ := mex_witness hT (show k < T a b by omega)
      have readV {i j} (hi : i = j → i < n) (l : T i j = k) : V i j := by
        dsimp only [V]
        split
        · next e => subst j; exact (diag i (hi rfl)).mpr l
        · exact l.ge
      exact ⟨a,b,hab,⟨(show k ≤ T a b by omega),d,hd,hd',readV (by omega) u,
        readV (by omega) v,readV (by omega) w⟩,e⟩
    obtain ⟨x,y,mem,z,d,hd,hd',_,u,v,w⟩ :=
      progress T hT k hk I greedy n s hs p q r hp hpq hsum
        (upper hp gp) (upper (by omega) gq) (upper (by omega) gr)
    have hx : x ≤ n := by omega
    have hy : y < n := by omega
    exact noSquare diag hx hy mem z hd hd' u v w

end OMA.R_oeis_a401735_R3_H2_R1_H1_R1
