import OMAReductions.R_LinearArboricityConjecture_linear_arboricity_conjecture_R2_H1_R1_H2_R2_H2_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/392366
-- Adaptation of the earlier regular variant by @yxchen-leo. The new theorem
-- tenEvenRegular deals also with zero degree, the empty vertex type, and
-- unrestricted order relative to k up to ten. It needs no assumption about
-- the absence of a Hamilton decomposition.
-- Credit: @yxchen-leo (general Walecki construction and the earlier regular variant)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/391716
-- Adapted from @yi908478-oss, Apache-2.0, at commit
-- 90c855cff48f6b40e93545d7983b0953c61a6cab (blob 40256bab272f5bf26982ef94811a1f6976afde13).
-- Modifications: new general Walecki lemma in Zigzag in place of the K6
-- table, and a new split covering all even degrees in the earlier regular variant.
-- Credit: @yi908478-oss
-- Source: https://doi.org/10.1002/jgt.3190080211
-- Source: https://doi.org/10.1002/net.3230110108
-- Source: https://sas.uwaterloo.ca/~rwoldfor/papers/pairwise/paper.pdf
/-!
For any m, restrict the m alternating paths on 2m vertices. The rank formula
proves unique coverage by assigning each edge its half-sum colour. This
handles all orders n ≤ 2(k+1), including every degree-eight case here.
For the remaining degrees four and six we use the finite rank argument of
#391716, with the original row checker and data. Its description follows.

Give vertex i weight 2^i. Maximise the sum of products of weights
over oriented edges by choosing the labelling. Comparing two labels
before and after a swap shows that their binary neighbourhood rows,
with the mutual edge removed, are ordered. Hence among unprocessed
columns with equal prefixes each new row must be nondecreasing.

RowScan generates every row with the prescribed degree compatible
with these inequalities. The hexadecimal integers are hints for the
positions of vertices along linear forests. The kernel checks the
enumeration, the rank tables, and unique coverage of each required edge.
-/

namespace RowScan

/-- Low i bits with exactly d ones. -/
def low : ℕ → ℕ → List ℕ
  | 0, d => if d == 0 then [0] else []
  | i+1, d => low i d ++ if d == 0 then [] else (low i (d-1)).map (2^i + ·)

/-- Collect the bits already specified, in increasing row order. -/
def col (x : ℕ) : List ℕ → ℕ
  | [] => 0
  | m::t => (if m.testBit x then 1 else 0) + 2 * col x t

def cnt (x : ℕ) : List ℕ → ℕ
  | [] => 0
  | m::t => (if m.testBit x then 1 else 0) + cnt x t

/-- Adjacent unprocessed columns with identical old entries must be sorted. -/
def sorted (t : List ℕ) (m : ℕ) : ℕ → Bool
  | 0 => true
  | j+1 => (!(m.testBit j) || m.testBit (j+1) || col j t != col (j+1) t) && sorted t m j

/-- Compare the current row with each previous row, skipping the mutual edge. -/
def compareOld (i m : ℕ) (j : ℕ) (t : List ℕ) : Bool :=
  match t with
  | [] => true
  | a::s => (if a.testBit i then decide (m + 2^i ≤ a + 2^j)
             else decide (m ≤ a)) && compareOld i m (j+1) s

def options (i d : ℕ) (t : List ℕ) : List ℕ :=
  let h := cnt i t
  if d < h then [] else
    let high := 2^(i+1) * col i t
    ((low i (d-h)).filter (fun a => sorted t a (i-1))).map (high + ·)
      |>.filter (fun a => compareOld i a (i+1) t)

def complete (d : ℕ) : ℕ → List ℕ → List (List ℕ)
  | 0, t => [t]
  | i+1, t => (options i d t).flatMap (fun m => complete d i (m :: t))

def word (p : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | i+1 => (if p i then 2^i else 0) + word p i

def weight (p : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | i+1 => weight p i + if p i then 1 else 0

theorem small (p : ℕ → Bool) (n : ℕ) : word p n < 2^n := by
  induction n with
  | zero => simp [word]
  | succ n ih => rw [word, pow_succ]; split <;> omega

theorem bit (p : ℕ → Bool) {i n : ℕ} (h : i < n) :
    (word p n).testBit i = p i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [word]
    rcases (show i ≤ n by omega).eq_or_lt with rfl|lt
    · split <;> simp_all [Nat.testBit_two_pow_add_eq,Nat.testBit_lt_two_pow (small p i)]
    · split
      · rw [Nat.testBit_two_pow_add_gt lt, ih lt]
      · rw [zero_add, ih lt]

theorem place (p : ℕ → Bool) {i n : ℕ} (h : i < n) (yes : p i = true) :
    2^i ≤ word p n := by
  by_contra! lt
  have f := Nat.testBit_lt_two_pow lt
  rw [bit _ h,yes] at f
  contradiction

theorem low_mem (p : ℕ → Bool) (i) : word p i ∈ low i (weight p i) := by
  induction i with
  | zero => simp [word,weight,low]
  | succ i ih =>
    rw [word,weight,low]
    rw [List.mem_append]
    cases h : p i
    · left; simpa using ih
    · right; simp [ih]

structure Canonical (n d : ℕ) (p : ℕ → ℕ → Bool) : Prop where
  diag : ∀ i < n, p i i = false
  rev : ∀ i < n, ∀ j < n, p i j = p j i
  deg : ∀ i < n, weight (p i) n = d
  ord : ∀ i j, i < j → j < n →
    if p j i then word (p i) n + 2^i ≤ word (p j) n + 2^j
    else word (p i) n ≤ word (p j) n

variable {n d : ℕ} {p : ℕ → ℕ → Bool}

def past (n : ℕ) (p : ℕ → ℕ → Bool) (k : ℕ) : List ℕ :=
  (List.range' k (n-k)).map (fun j => word (p j) n)

theorem past_eq {k : ℕ} (h : k < n) :
    past n p k = word (p k) n :: past n p (k+1) := by
  unfold past
  rw [show n-k = n-(k+1)+1 by omega, List.range'_succ, List.map_cons]

theorem split_high (H : Canonical n d p) (x : ℕ) (hx : x < n) {k : ℕ} (hk : k ≤ n) :
    word (p x) n = 2^k * col x (past n p k) + word (p x) k ∧
    weight (p x) n = cnt x (past n p k) + weight (p x) k := by
  induction hk using Nat.decreasingInduction with
  | self => simp [past,col,cnt]
  | of_succ k hk ih =>
    rw [past_eq hk,col,cnt,bit _ hx,H.rev k hk x hx]
    rw [word,weight,pow_succ] at ih
    cases h : p x k <;> simp only [h, Bool.false_eq_true, ↓reduceIte] at ih ⊢ <;>
      constructor <;> nlinarith [ih.1,ih.2]

theorem columns (H : Canonical n d p) {i j : ℕ} (hi : i < n) (hj : j+1 < i)
    (left : p i j = true) (right : p i (j+1) = false)
    (same : col j (past n p (i+1)) = col (j+1) (past n p (i+1))) : False := by
  have a := (split_high (k := i+1) H j (by omega) hi).1
  have b := (split_high (k := i+1) H (j+1) (by omega) hi).1
  have l : p j i = true := (H.rev _ (by omega) _ hi).trans left
  have r : p (j+1) i = false := (H.rev _ (by omega) _ hi).trans right
  rw [word,l,same] at a
  rw [word,r] at b
  simp only [Bool.false_eq_true, ↓reduceIte] at a b
  have ord := H.ord j (j+1) (by omega) (by omega)
  have lt := small (p (j+1)) i
  split at ord
  · rename_i h
    have := place (p j) hj ((H.rev _ (by omega) _ (by omega)).trans h)
    omega
  · omega

theorem sorted_rows (H : Canonical n d p) {i : ℕ} (hi : i < n) {k : ℕ} (hk : k ≤ i-1) :
    sorted (past n p (i+1)) (word (p i) i) k = true := by
  induction k with
  | zero => rfl
  | succ j ih =>
    have hj : j+1 < i := by omega
    rw [sorted, Bool.and_eq_true]
    refine ⟨?_, ih (by omega)⟩
    rw [bit _ (by omega),bit _ hj]
    cases l : p i j
    · simp
    cases r : p i (j+1)
    · have ne := fun h => columns H hi hj l r h
      simpa using (show col j (past n p (i+1)) ≠ col (j+1) (past n p (i+1)) from ne)
    · simp

theorem compare_rows (H : Canonical n d p) {i k : ℕ} (lt : i < k) (hk : k ≤ n) :
    compareOld i (word (p i) n) k (past n p k) = true := by
  induction hk using Nat.decreasingInduction with
  | self => simp [past,compareOld]
  | of_succ k hk ih =>
    rw [past_eq hk,compareOld, Bool.and_eq_true,bit _ (by omega)]
    refine ⟨?_, ih (by omega)⟩
    have q := H.ord _ _ lt hk
    split at q <;> rename_i h <;> simpa [h] using q

theorem select (H : Canonical n d p) {i : ℕ} (hi : i < n) :
    word (p i) n ∈ options i d (past n p (i+1)) := by
  obtain ⟨a,b⟩ := split_high (k := i+1) H i hi hi
  rw [word,H.diag _ hi,if_neg Bool.false_ne_true,zero_add] at a
  rw [H.deg _ hi,weight,H.diag _ hi,if_neg Bool.false_ne_true,add_zero] at b
  unfold options
  dsimp only
  rw [if_neg (by omega),List.mem_filter]
  refine ⟨List.mem_map.mpr ⟨word (p i) i, List.mem_filter.mpr ⟨?_,sorted_rows H hi (le_refl _)⟩,
    a.symm⟩,compare_rows H (by omega) hi⟩
  rw [show d - cnt i (past n p (i+1)) = weight (p i) i by omega]
  exact low_mem _ _

theorem exhaust (H : Canonical n d p) {k : ℕ} (hk : k ≤ n) :
    past n p 0 ∈ complete d k (past n p k) := by
  induction k with
  | zero => simp [complete]
  | succ i ih =>
    rw [complete,List.mem_flatMap]
    refine ⟨_,select H hk,?_⟩
    rw [← past_eq hk]
    exact ih (by omega)

theorem generate (H : Canonical n d p) : past n p 0 ∈ complete d n [] := by
  simpa [show past n p n = [] by simp [past]] using exhaust H (le_refl _)


end RowScan

section
open SimpleGraph Finset
open scoped Classical

namespace RowScan

variable {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

def around (f : V → ℕ) (x : V) : ℕ := ∑ y, if G.Adj x y then f y else 0

def score (f g : V → ℕ) : ℕ := ∑ x, f x * around G g x

theorem mirror (f g : V → ℕ) : score G f g = score G g f := by
  simp only [score,around,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  by_cases h : G.Adj x y
  · simp [h,h.symm,mul_comm]
  · simp [h,show ¬ G.Adj y x from fun a => h a.symm]

variable {G}

def Trade (x y : V) (s : ℕ) (f g : V → ℕ) : Prop :=
  ∀ z, g z + (if z = y then s else 0) = f z + (if z = x then s else 0)

theorem exchange {x y : V} {s : ℕ} {f g : V → ℕ} (h : Trade x y s f g)
    (u : V → ℕ) :
    (∑ z, g z * u z) + s * u y = (∑ z, f z * u z) + s * u x := by
  have e := sum_congr (s₁ := univ) rfl fun z _ => congrArg (· * u z) (h z)
  simpa only [add_mul, ite_mul, zero_mul, sum_add_distrib, sum_ite_eq', mem_univ,
    ↓reduceIte] using e

theorem exchange_at {x y : V} {s : ℕ} {f g : V → ℕ} (h : Trade x y s f g)
    (v : V) :
    around G g v + (if G.Adj v y then s else 0) =
    around G f v + (if G.Adj v x then s else 0) := by
  have e := exchange h (fun z => if G.Adj v z then 1 else 0)
  simpa only [around,mul_ite,mul_one,mul_zero] using e

theorem improves {x y : V} {s : ℕ} {f g : V → ℕ}
    (h : Trade x y s f g) (step : f y = f x + s) (hs : 0 < s)
    (maximal : score G g g ≤ score G f f) :
    if G.Adj y x then around G f x + f x ≤ around G f y + f y
    else around G f x ≤ around G f y := by
  have a : score G g g + s * around G g y =
      score G f g + s * around G g x := exchange h _
  have b : score G g f + s * around G f y =
      score G f f + s * around G f x := exchange h _
  rw [mirror] at b
  have c := exchange_at (G := G) h x
  have d := exchange_at (G := G) h y
  split
  · rename_i adj
    simp only [adj,adj.symm,G.irrefl,↓reduceIte,add_zero] at c d
    apply Nat.le_of_mul_le_mul_left _ hs
    linarith [congrArg (s * ·) c, congrArg (s * ·) d, congrArg (s * ·) step]
  · rename_i nadj
    simp only [nadj,show ¬G.Adj x y from fun h => nadj h.symm,G.irrefl,
      ↓reduceIte,add_zero] at c d
    apply Nat.le_of_mul_le_mul_left _ hs
    linarith [congrArg (s * ·) c, congrArg (s * ·) d, congrArg (s * ·) step]


variable {n : ℕ}

def power (e : V ≃ Fin n) (x : V) : ℕ := 2 ^ (e x).val

def matrix (G : SimpleGraph V) [DecidableRel G.Adj] (e : V ≃ Fin n) (i j : ℕ) : Bool :=
  if hi : i < n then
    if hj : j < n then decide (G.Adj (e.symm ⟨i,hi⟩) (e.symm ⟨j,hj⟩)) else false
  else false

omit [Fintype V] in
theorem at_indices (e : V ≃ Fin n) (i j : Fin n) :
    matrix G e i.val j.val = decide (G.Adj (e.symm i) (e.symm j)) := by
  simp [matrix]

theorem word_as_sum (b : ℕ → Bool) (m : ℕ) :
    word b m = ∑ i ∈ range m, if b i then 2^i else 0 := by
  induction m with
  | zero => simp [word]
  | succ m ih => rw [word, sum_range_succ, ih,add_comm]

theorem count_as_sum (b : ℕ → Bool) (m : ℕ) :
    weight b m = ∑ i ∈ range m, if b i then 1 else 0 := by
  induction m with
  | zero => simp [weight]
  | succ m ih => rw [weight, sum_range_succ, ih]

theorem word_row (e : V ≃ Fin n) (i : Fin n) :
    word (matrix G e i.val) n = around G (power e) (e.symm i) := by
  rw [word_as_sum, ← Fin.sum_univ_eq_sum_range,around]
  refine Fintype.sum_equiv e.symm _ _ fun j => ?_
  simp [at_indices, power]

theorem weight_row (e : V ≃ Fin n) (i : Fin n) :
    weight (matrix G e i.val) n = G.degree (e.symm i) := by
  rw [count_as_sum, ← Fin.sum_univ_eq_sum_range, ← G.card_neighborFinset_eq_degree]
  have eq : G.neighborFinset (e.symm i) = univ.filter (G.Adj (e.symm i)) := by
    ext x; simp
  have aux : (univ.filter (G.Adj (e.symm i))).card =
      ∑ x, if G.Adj (e.symm i) x then (1 : ℕ) else 0 := by
    rw [← sum_filter]; simp
  rw [eq, aux]
  refine Fintype.sum_equiv e.symm _ _ fun j => ?_
  simp [at_indices]

theorem swap_best (e : V ≃ Fin n)
    (best : ∀ f : V ≃ Fin n, score G (power f) (power f) ≤ score G (power e) (power e))
    (x y : V) (hlt : (e x).val < (e y).val) :
    if G.Adj y x then around G (power e) x + power e x ≤ around G (power e) y + power e y
    else around G (power e) x ≤ around G (power e) y := by
  have h : power e x < power e y := Nat.pow_lt_pow_right (by decide) hlt
  let s := power e y - power e x
  let g := (Equiv.swap x y).trans e
  have step : power e y = power e x + s := by unfold s; omega
  have ne : x ≠ y := by rintro rfl; omega
  refine improves (s := s) (g := power g) ?_ step (by omega) (best g)
  intro z
  have same (z : V) : power g z = power e (Equiv.swap x y z) := rfl
  rw [same]
  by_cases a : z = x
  · subst z; simp [ne, step]
  by_cases b : z = y
  · subst z; simp [ne.symm, step]
  simp [a,b,Equiv.swap_apply_of_ne_of_ne a b]

theorem relabel (hn : Fintype.card V = n) {d : ℕ} (regular : ∀ v, G.degree v = d) :
    ∃ e : V ≃ Fin n, Canonical n d (matrix G e) := by
  let f := fun e : V ≃ Fin n => score G (power e) (power e)
  obtain ⟨e,_,h⟩ := exists_max_image (univ : Finset (V ≃ Fin n)) f
    ⟨Fintype.equivFinOfCardEq hn,mem_univ _⟩
  refine ⟨e,?_,?_,?_,?_⟩
  · intro i hi; simp [matrix,hi]
  · intro i hi j hj; simp [matrix,hi,hj,adj_comm]
  · intro i hi; exact (weight_row (G := G) e ⟨i,hi⟩).trans (regular _)
  · intro i j lt hj
    let a : Fin n := ⟨i,lt.trans hj⟩
    let b : Fin n := ⟨j,hj⟩
    have o := swap_best (G := G) e (fun g => h g (mem_univ _)) (e.symm a) (e.symm b)
      (by simpa using (show a.val < b.val from lt))
    change if matrix G e b.val a.val then
      word (matrix G e a.val) n + 2^a.val ≤ word (matrix G e b.val) n + 2^b.val
      else word (matrix G e a.val) n ≤ word (matrix G e b.val) n
    rw [at_indices,word_row,word_row]
    simpa [power] using o


end RowScan

end

namespace RowScan

/-- Five bits per vertex position, ten slots per colour. -/
def atRank (u a x : ℕ) : ℕ := (u >>> (5 * (10*a + x))) % 32

def allN (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | i+1 => f i && allN f i

def someN (f : ℕ → Bool) : ℕ → Bool
  | 0 => false
  | i+1 => f i || someN f i

def consecutive (u x y a : ℕ) : Bool :=
  let s := atRank u a x
  let t := atRank u a y
  s+1 == t || t+1 == s

def edgeOK (k u x y : ℕ) : Bool :=
  someN (fun a => consecutive u x y a &&
    allN (fun b => !consecutive u x y b || b == a) k) k

def verify (n k : ℕ) (inv : Bool) (rows : List ℕ) (u : ℕ) : Bool :=
  allN (fun x => allN (fun y =>
    allN (fun a => atRank u a x != atRank u a y) k &&
      ((rows[x]?.getD 0).testBit y == inv || edgeOK k u x y)) x) n

def verifyAll (n k : ℕ) (inv : Bool) : List (List ℕ) → List ℕ → Bool
  | [], _ => true
  | _::_, [] => false
  | t::ts, u::us => verify n k inv t u && verifyAll n k inv ts us

theorem allN_spec (f : ℕ → Bool) (i : ℕ) :
    allN f i = true ↔ ∀ x < i, f x = true := by
  induction i with
  | zero => simp [allN]
  | succ i ih => rw [allN, Bool.and_eq_true, ih, Nat.forall_lt_succ_right, and_comm]

theorem someN_spec (f : ℕ → Bool) (i : ℕ) :
    someN f i = true ↔ ∃ x < i, f x = true := by
  induction i with
  | zero => simp [someN]
  | succ i ih =>
    rw [someN,Bool.or_eq_true,ih]
    constructor
    · rintro (h|⟨j,h,e⟩)
      · exact ⟨i,by omega,h⟩
      · exact ⟨j,by omega,e⟩
    · rintro ⟨j,h,e⟩
      rcases (show j ≤ i by omega).eq_or_lt with rfl|lt
      · exact Or.inl e
      · exact Or.inr ⟨j,lt,e⟩

def Solved (n k : ℕ) (inv : Bool) (ts : List (List ℕ)) : Prop :=
  ∀ t ∈ ts, ∃ u, verify n k inv t u = true

theorem validated {n k : ℕ} {inv : Bool} {ts : List (List ℕ)} (us : List ℕ)
    (h : verifyAll n k inv ts us = true) : Solved n k inv ts := by
  induction ts generalizing us with
  | nil => simp [Solved]
  | cons t ts ih =>
    cases us with
    | nil => simp [verifyAll] at h
    | cons u us =>
      rw [verifyAll, Bool.and_eq_true] at h
      intro x hx
      rcases List.mem_cons.mp hx with rfl|ht
      · exact ⟨u,h.1⟩
      · exact ih _ h.2 _ ht

def fronts (d c : ℕ) : ℕ → List ℕ → List (List ℕ)
  | 0, t => [t]
  | i+1, t => (options (c+i) d t).flatMap (fun m => fronts d c i (m::t))

theorem cut_rows (d c i : ℕ) (t : List ℕ) :
    complete d (c+i) t = (fronts d c i t).flatMap (complete d c) := by
  induction i generalizing t with
  | zero => simp [fronts]
  | succ i ih =>
    rw [Nat.add_succ,complete,fronts,List.flatMap_assoc]
    exact congrArg (fun f => (options (c+i) d t).flatMap f) (funext fun a => ih (a::t))

theorem join {n k d c i : ℕ} {inv : Bool} (ts : List (List ℕ))
    (split : fronts d c i [] = ts)
    (done : ∀ t ∈ ts, Solved n k inv (complete d c t)) :
    Solved n k inv (complete d (c+i) []) := by
  intro rows hr
  rw [cut_rows,split,List.mem_flatMap] at hr
  obtain ⟨t,ht,h⟩ := hr
  exact done _ ht _ h


end RowScan

open SimpleGraph LinearArboricityConjecture

namespace PathRanks

variable {V : Type}

def Next (a b : ℕ) : Prop := a + 1 = b ∨ b + 1 = a

local instance (a b : ℕ) : Decidable (Next a b) := by unfold Next; infer_instance

theorem linear (G : SimpleGraph V) (f : V → ℕ) (inj : Function.Injective f)
    (step : ∀ x y, G.Adj x y → Next (f x) (f y)) : IsLinearForest G := by
  have bridge (x y : V) (e : f x + 1 = f y) : G.IsBridge s(x, y) := by
    apply isBridge_iff.mpr
    rintro ⟨p⟩
    have cut {a b : V} (p : (G.deleteEdges {s(x,y)}).Walk a b) : f a ≤ f x → f b ≤ f x := by
      induction p with
      | nil => exact id
      | @cons a b c h q ih =>
        intro ha
        apply ih
        obtain ⟨hadj,havoid⟩ := deleteEdges_adj.mp h
        have hstep := step _ _ hadj
        unfold Next at hstep
        by_contra! bad
        have ha' : a = x := inj (by omega)
        have hb' : b = y := inj (by omega)
        apply havoid
        rw [ha',hb']
        exact Set.mem_singleton _
    have := cut p (le_refl _)
    omega
  constructor
  · rw [isAcyclic_iff_forall_isBridge]
    rintro ⟨x,y⟩ he
    rcases step x y ((G.mem_edgeSet).mp he) with h|h
    · exact bridge _ _ h
    · change G.IsBridge s(x,y)
      rw [Sym2.eq_swap]
      exact bridge _ _ h
  · intro v
    have h : (G.neighborSet v).ncard ≤ ({f v - 1, f v + 1} : Set ℕ).ncard := by
      apply Set.ncard_le_ncard_of_injOn f _ (inj.injOn)
      intro x hx
      have h := step v x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      unfold Next at h
      omega
    apply h.trans
    exact (Set.ncard_insert_le (f v - 1) ({f v + 1} : Set ℕ)).trans (by simp)

theorem arrange {n k : ℕ} (G : SimpleGraph V) (f : V → Fin n) (finj : Function.Injective f)
    (pos : Fin k → Fin n → ℕ)
    (hinj : ∀ i x y, pos i x = pos i y → x = y)
    (covers : ∀ u v, G.Adj u v → ∃ i, Next (pos i (f u)) (pos i (f v)) ∧
      ∀ j, Next (pos j (f u)) (pos j (f v)) → j = i) :
    HasLinearForestDecomposition G k := by
  let D : Fin k → SimpleGraph V := fun i => {
    Adj u v := G.Adj u v ∧ Next (pos i (f u)) (pos i (f v))
    symm := ⟨fun _ _ h => ⟨h.1.symm,(show _ ∨ _ from h.2).elim (fun e => Or.inr e) (fun e => Or.inl e)⟩⟩
    loopless := ⟨fun x h => h.1.ne rfl⟩ }
  refine ⟨D, fun i => ⟨linear (D i) (fun u => pos i (f u)) ?_ (fun _ _ h => h.2),
    fun _ _ h => h.1⟩, fun u v => ?_⟩
  · exact fun {_ _} h => finj (hinj i _ _ h)
  · constructor
    · intro e
      obtain ⟨i,h,unique⟩ := covers u v e
      exact ⟨i,⟨e,h⟩,fun j hj => unique _ hj.2⟩
    · rintro ⟨i,h,_⟩
      exact h.1

open RowScan

theorem bits_in_row {n : ℕ} {p : ℕ → ℕ → Bool} (x y : Fin n) :
    ((past n p 0)[x.val]?.getD 0).testBit y.val = p x.val y.val := by
  have h : (past n p 0)[x.val]? = some (word (p x.val) n) := by
    rw [List.getElem?_eq_getElem (by simp [past])]
    simp [past]
  rw [h]
  exact bit _ y.isLt

theorem compare_edge {u x y k : ℕ} (h : edgeOK k u x y = true) :
    ∃ i : Fin k, Next (atRank u i.val x) (atRank u i.val y) ∧
      ∀ j : Fin k, Next (atRank u j.val x) (atRank u j.val y) → j = i := by
  rw [edgeOK,someN_spec] at h
  obtain ⟨i,lt,hi⟩ := h
  rw [Bool.and_eq_true,allN_spec] at hi
  refine ⟨⟨i,lt⟩,?_,?_⟩
  · simpa [consecutive, Next] using hi.1
  · intro j hj
    have e : consecutive u x y j.val = true := by simpa [consecutive, Next] using hj
    exact Fin.ext (by simpa [e] using hi.2 j.val j.isLt)

theorem checked [Fintype V] (G H : SimpleGraph V) [DecidableRel H.Adj]
    {n d k : ℕ} {inv : Bool} (hn : Fintype.card V = n)
    (reg : ∀ v, H.degree v = d)
    (sub : ∀ x y, G.Adj x y → decide (H.Adj x y) ≠ inv)
    (sol : Solved n k inv (complete d n [])) : HasLinearForestDecomposition G k := by
  obtain ⟨e,prop⟩ := relabel hn reg
  obtain ⟨u,ok⟩ := sol _ (generate prop)
  have rel (x y : Fin n) (lt : y.val < x.val) :
      (∀ i < k, atRank u i x.val ≠ atRank u i y.val) ∧
      (decide (H.Adj (e.symm x) (e.symm y)) ≠ inv → edgeOK k u x.val y.val = true) := by
    have z := (allN_spec _ _).mp ((allN_spec _ _).mp ok x.val x.isLt) y.val lt
    rw [Bool.and_eq_true,allN_spec,bits_in_row,at_indices,Bool.or_eq_true,beq_iff_eq] at z
    exact ⟨fun i hi => by simpa using z.1 _ hi, fun h => z.2.resolve_left h⟩
  have okEdge (x y : V) (h : G.Adj x y) (lt : (e y).val < (e x).val) :
      edgeOK k u (e x).val (e y).val = true := by
    apply (rel _ _ lt).2
    simpa using sub _ _ h
  apply arrange G e e.injective (fun a x => atRank u a.val x.val)
  · intro i x y h
    rcases lt_trichotomy x.val y.val with l|l|l
    · exact ((rel y x l).1 i.val i.isLt h.symm).elim
    · exact Fin.ext l
    · exact ((rel x y l).1 i.val i.isLt h).elim
  · intro x y h
    rcases lt_trichotomy (e y).val (e x).val with l|l|l
    · exact compare_edge (okEdge x y h l)
    · exact (h.ne (e.injective (Fin.ext l.symm))).elim
    · obtain ⟨i,a,b⟩ := compare_edge (okEdge y x h.symm l)
      refine ⟨i,?_,fun j hj => b j ?_⟩
      · exact Or.symm a
      · exact Or.symm hj

end PathRanks

namespace RowScan

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w7_4_3_0_0 : Solved 7 3 false (complete 4 5 [83,60]) := by
  apply validated
    [0x20a6088800000609ca320000010a138c02]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w7_4_3_0_1 : Solved 7 3 false (complete 4 5 [90,60]) := by
  apply validated
    [0x2087288600000638ca201000010e600c22]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w7_4_3_0_2 : Solved 7 3 false (complete 4 5 [92,60]) := by
  apply validated
    [0x15072044000007118232800000447200a6]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w7_4_3_0 : Solved 7 3 false (complete 4 7 []) := by
  refine join (d := 4) (c := 5) (i := 2)
    [[83,60],
      [90,60],
      [92,60]] (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨w7_4_3_0_0,w7_4_3_0_1,w7_4_3_0_2,by simp⟩

end RowScan

namespace RowScan

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w8_4_3_0_0 : Solved 8 3 false (complete 4 6 [135,120]) := by
  apply validated
    [0x1a4e5119000010538c201100020d2538808]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w8_4_3_0_1 : Solved 8 3 false (complete 4 6 [166,120]) := by
  apply validated
    [0x4a0e119440000871a422300002a04621c01,
     0x18827224c00012538044184001a044284e0,
     0x490683080700107090653000019c8911820,
     0x1a50209ca000124408c118000104c818085,
     0x498a111c8000068208c138000190e911801]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w8_4_3_0_2 : Solved 8 3 false (complete 4 6 [180,120]) := by
  apply validated
    [0x4982721440000c7484a3200001106141807,
     0x395260904000102090e60140031ca249020,
     0x490e540c40001280986401400320e510083,
     0x490e2414c0000c94144400c003990510064,
     0x49d0620860000e9198440140010506180a4,
     0x390c548c40000c80144309000190a911c01]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w8_4_3_0_3 : Solved 8 3 false (complete 4 6 [184,120]) := by
  apply validated
    [0x48ce2218a0000c74144400c001a487100a6]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w8_4_3_0 : Solved 8 3 false (complete 4 8 []) := by
  refine join (d := 4) (c := 6) (i := 2)
    [[135,120],
      [166,120],
      [180,120],
      [184,120]] (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨w8_4_3_0_0,w8_4_3_0_1,w8_4_3_0_2,w8_4_3_0_3,by simp⟩

end RowScan

namespace RowScan

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w9_4_3_0_0 : Solved 9 3 false (complete 4 7 [270,240]) := by
  apply validated
    [0xa09c692804802542410233000a1a427114c0,
     0x22ace132480009413208928008490e119406,
     0x752066494400282549c64018020a8a8200e6,
     0x9510c838c4002867494402180821c2a30c02,
     0xa49c6540806009450a0e4480091a8c828820,
     0xa404c3014440106a29cc9100092a84831001]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w9_4_3_0_1 : Solved 9 3 false (complete 4 7 [332,240]) := by
  apply validated
    [0xa10525190e002927208a030c09128c8204e0,
     0xa4946710086028a30a4c74000410caa484e0,
     0xa2a4e130d00025412a0663800a31d2219404,
     0xa4a046204e00214709443018072290628c20,
     0x942cc129c6001d4119925100074a0c418041,
     0xa40cc129c0400c88508a1380032904a49c20,
     0xa490c13a06000d48208c009c0a4248538460,
     0x3228412a0e0028e1224661000a4242619404,
     0x5228411a0e0024c1520851000a424c1180a4,
     0xa3052828c0200943305092800a4a06611420,
     0x95204131005024c1520a41000a3a04519820,
     0xa49c8328402024c1520a4100072984a49020,
     0x83a84130c80024c1520651000a424c128c04,
     0x9520a430460024c1520a41000a3a0a301822,
     0x41a8a8118e00214129cc3008072994911001,
     0x83994408ca0009030a887280054282438803,
     0x410d470a0c00214139443018052284640c20,
     0x851ca2200c3028c4124a7400084a8e411406,
     0xa4a08230460008c30a8854000a21849180e8,
     0x9428c129c6001942414241800a19126100e8,
     0x2504a722408018aa09c8818006524a241020,
     0x5411413a46001d0a198a10080a31d2241020,
     0x531121520600184a29c282000a1050600ca4,
     0xa488a7180240248a32043380064a8a440803,
     0xa49841410a001d460a0a22000a31d2119404,
     0x3228412a0e0028e40a4a61800a42426180a4,
     0x63a8a440460028e40a4a61800a4242618085,
     0xa41c6430405014c40a147180071a8c811420,
     0x63a8a44046001c66520222800a41c2430043,
     0x8504c711003010654054238008190ea11820,
     0x73216a284600214509c83300024242401cc5,
     0x732141494600094608d042800a2150718041,
     0x94284509c8000d47209213000a41c6430022,
     0xa32d214146002846224283800941c6430041,
     0xa490c72846001d4640489100082154718022,
     0xa40c2611005018aa09c88180072990251020,
     0x83954131060028e908c46200045246538041,
     0xa49c4131060024a80a8871800a31d2119404,
     0x63a8a448460024ca0a0851000a1050618085,
     0x73154911003028e920466280035208249820]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w9_4_3_0_2 : Solved 9 3 false (complete 4 7 [360,240]) := by
  apply validated
    [0x83a8c309440028e4484c51800641c4551001,
     0x75192209480025444184019c064a84540480,
     0x851d2209460020e6504642800a3904930c01,
     0x41ac47484c001d4640483280093144839001,
     0xa188c82040502544320471800851d2219401,
     0x932848284800284309506200095190311401,
     0x41954811807028c43a44818007524c2180a4,
     0xa120660948002545404861800220d0151807,
     0x71182a2a48002546404851000a31c6928041,
     0x851d2530c4002907184a6008073286828041,
     0x251428218e000c8a408a13800a424e311401,
     0x2520264900501d0959865100092a0c301c41,
     0x9520243080301d44321231000a3990228064,
     0x95206511c060206a21c462800a3992228064,
     0x62a8e920c4001d4921840194075192119404,
     0x941d66208030110a08ce6100074990411420,
     0x320941418070090a08ce62800a1904839420,
     0xa2a488308600214519c26008084a8e520801,
     0x92a1472080301d0a218432800a10468280c7,
     0x52186a40809028e5125041800a3992518041,
     0x83914330440009491848538002404ea200c5,
     0x9428e43080301548218471800a2150618022,
     0xa495061100301d4919844280093290228083,
     0x9428e620803028c8124a41800a10527200a6,
     0x7428c14946001d4919825200075192518041,
     0xa4948709860024ca404a4100064a90518041,
     0xa4882728c06024ca408a4180064a90520801,
     0xa4882728c06019075144418008328e428801,
     0x7520c3094020212451cc31000a31d0328041,
     0x9520653880601949394441800a320e328041]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w9_4_3_0_3 : Solved 9 3 false (complete 4 7 [368,240]) := by
  apply validated
    [0xa424a71880400945484e4400095190328440,
     0x75196928c400214309ca401807424c328041,
     0x95190438803028a7224481800831d4518022,
     0xb48947184a001d0a19824280093a04618085,
     0x851cc11940400864505073000a40d2711420]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w9_4_3_0 : Solved 9 3 false (complete 4 9 []) := by
  refine join (d := 4) (c := 7) (i := 2)
    [[270,240],
      [332,240],
      [360,240],
      [368,240]] (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨w9_4_3_0_0,w9_4_3_0_1,w9_4_3_0_2,w9_4_3_0_3,by simp⟩

end RowScan

namespace RowScan

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_0_0 : Solved 10 3 false (complete 4 6 [523,531,540,480]) := by
  apply validated
    [0x12660d0b29c4052d2339440321650a86641c09,
     0x8361c2a408c01182b49ca44010b09d2219406,
     0x18540d47218405256622040194ab0988940c02,
     0xe66202b494605912138ca6400ab3248110107,
     0x12640587594604acc34048011c835952710540,
     0x14748488618604acc140c4401d491ace540440]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_0_1 : Solved 10 3 false (complete 4 6 [526,531,540,480]) := by
  apply validated
    [0x18959caa220401aca911d404194b2a46700482,
     0x1862282549c6052d2411c251814722d2230403,
     0x14c124e1414602916249c030a9034ace2204c0,
     0x1630a4e2410c0299840a8e81806b22447020a6,
     0xca2b1044ac401aca8128e04994b3a4a200cc4,
     0x1685182921c40530a148c47011491ace540440,
     0xc22b0ea404805a827224c8180cb4144950083,
     0x1871ad24518405a8670a4a0309475912130c02,
     0x1860a9024946052ce9094624014359d2221801,
     0x1824288128ce052c2448867281415a4a3020e6,
     0xac221433ac4059106508603a48558d2640801,
     0x6c129013aca01aca8128e0499072244b30460,
     0xc56246b4104032ce12a5430216432823024e8]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_0_2 : Solved 10 3 false (complete 4 6 [531,531,540,480]) := by
  apply validated
    [0xea218255a4601282c324a8200c758ca900482,
     0x1875848a418604acc14086401d491acc828440,
     0xc919564428406216612424028c758ca900482,
     0xec30d2552c4052c874984028ca85902938803,
     0x8a184e2624c02ace122923021491ace540440,
     0x1861ad0a394405a86831001388cb388aa49001]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_0_3 : Solved 10 3 false (complete 4 6 [519,538,540,480]) := by
  apply validated
    [0x183584ca408a010ccb0a4882804b384aa41009,
     0x18a3848640c05291660a50301ce342cc412920,
     0x1843854640c0910d6131127280cb288e950480,
     0x18642c27494604a161194e41010b38523200c5]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_0_4 : Solved 10 3 false (complete 4 6 [531,538,540,480]) := by
  apply validated
    [0x1865a46a394403ac860a460288a65a48710408,
     0x10c3a88b3144052c89394401a12159904008e3,
     0xcc115480ac801888b484e6029644194718520,
     0x18b124ea09880410e90aca33012b11903010e5,
     0x18a18502224c02146b0a4e81010359d22200c5,
     0x188205661a54052d27098a3401664284728c04,
     0x14222588184c05a8c809462381445992310107,
     0x1665110538860399830ad250090b0a4e510c04,
     0x189594e440c40214e3099690086b39440428c9,
     0x1845852228ce052ca919c412016519d4410109,
     0x18b3a4aa310402848b49c401a86b49048018a7,
     0x1881854221cc03a0cb0a4432804958c2640085,
     0x168504a931040291893a8235808b4946750402,
     0x149584e22a060628c819441380695904851801,
     0x185585264106010ccb0a8e9281662282338128,
     0x18251506484803156139123501464ac4828c01,
     0x18359c24488c029121588674010b2a4e430801,
     0x1893956650c4052c6909ca0121244056339406,
     0x1823954640480424e12ac83301035a4e221801,
     0x18251103384a05248159506180cb29c2920043,
     0x1646214930c401896749420520493856831005]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_0_5 : Solved 10 3 false (complete 4 6 [533,538,540,480]) := by
  apply validated
    [0x1864ac6a394404a02b21c4500d0b48ce500824,
     0x188504c249c802146b099281004b48468280c7,
     0x18959c265104049868594271014b1192122007,
     0x18a184e2224c0424eb094623010359d2411801,
     0x146125880946052d23094e4009232ad0411c20,
     0x189594e452040599025148048d4b1a4a2020e6,
     0x188305453a46010d670a125501435a4a2020c7,
     0x10c3a42a3104058cc149c82280a45a4c338402,
     0x18a184a2224e02146b0a4c71006959048014c7,
     0x186404872a86031ca958c282008b4946640402,
     0x188584a249c8052cc919c41281662054718109,
     0x185585264106010ccb0a8e92804b284e450109,
     0x1424b0a83048052cc1488e32804558524300e8,
     0x18959c261208010d2159487400893ac6830041,
     0x189590e540c4042427289640192132d0228083,
     0x1465852241480524ac099022004b3048a38128,
     0x147615264046052d2309ca24012122163280c7,
     0x14360522418a02988b484ea1816122903280e6,
     0x1874acaa3046031ca11ad222012132d0228083,
     0x18959865120074a0cb21c23280cb494e251020,
     0x18b2a46432040585462090049c895946640402,
     0x18538549310602146b0a907100cb494ea11001,
     0x182228e8184c020ca1589283004b48468300a4,
     0x1855a4e8208603a02622563014eb1a4c412801]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_0_6 : Solved 10 3 false (complete 4 6 [534,538,540,480]) := by
  apply validated
    [0x18959ca85104012ca1490e0320c55a4e201103,
     0x149310256206059543404c7480eb1990a11401,
     0x185428693904052d27288604108858ca938801,
     0x18a2a06911cc02988b08ce90084b3846542809,
     0x18252087184a05248b0a0a6180cb284e448043,
     0x1823a8a830480424e5091633010359d2411801,
     0x1875a4aa30c405242b39468019682854720043,
     0x18a184e2494062988b40527180eb1990a11420,
     0x18239163484c041d2122cc30152b1a0a221c20,
     0x10c228eb304605256139468010cb4944851020,
     0x1824956a384805a8880a4a61804b184e550109,
     0x1256214720803314e9191624016909ca012064]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_0_7 : Solved 10 3 false (complete 4 6 [537,538,540,480]) := by
  apply validated
    [0x183584ca120a020ceb0a4c2400c959ca818402,
     0x18a18504124c031d650a069500cb28ce250109,
     0x1256206b3904019049598070a06959c4851401,
     0x1835a424408c029121588674008b4146938041,
     0x18251ca6484803a0c15a443280885946a38022,
     0x12c51506204405a881424a718161428a710064,
     0x14761126184022146b4a8c810161228e518109]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_0_8 : Solved 10 3 false (complete 4 6 [538,538,540,480]) := by
  apply validated
    [0x4b320243a9201888c30548281664284928c04,
     0x18241943384a052c69090e5100e342cca11401,
     0x10c49c8b308035a903309252012132d07180a4]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_0_9 : Solved 10 3 false (complete 4 6 [531,540,540,480]) := by
  apply validated
    [0x1881854249ca011c6b099242814b1a4e510101,
     0x18259526404805a8e128d282006b4904a41801,
     0x18758489198055a8a811c86180695888a41801,
     0x18832c6929c405a90129cc3008882ac6a38022,
     0x10c11d465848018889385664016122143280c7,
     0x18a11103484c03a16622423280a122cc81812a,
     0x62628e8094c030ca1589244004b4046939404,
     0x1824956a3848059d41219091808558ce250128]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_0_10 : Solved 10 3 false (complete 4 6 [538,540,540,480]) := by
  apply validated
    [0x185520264906052d22384a8180cb194e250109,
     0x18550ce412408190493ac26401461ad2239420,
     0x10c51c8b30803214685a846381660914338128]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_0_11 : Solved 10 3 false (complete 4 6 [540,540,540,480]) := by
  apply validated []
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_0_12 : Solved 10 3 false (complete 4 6 [519,774,664,480]) := by
  apply validated
    [0xac5208111c6010cc159125381274048b30c05]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_0_13 : Solved 10 3 false (complete 4 6 [533,774,664,480]) := by
  apply validated
    [0x1496048830ca032ce50a464401641a14728806,
     0xec4182522860488cb40c272816a490e2014c3,
     0x18a28ce2499003ad04328430150732563100a4,
     0x18b324281940251167494681006940966280e1,
     0x62621470aca012ca11a50720169504a8180e6,
     0x1820a0aa19c0410d61311253810b3912311820,
     0x1895942441c603ac88328232816a488e430403,
     0x16c5206721440590c850c27025652290230061,
     0x12c4288b198405a02550ce4019283ac82018a3,
     0x189584c2410e012cc30a9072816a490e230c01,
     0x10c3a44a0988049561410c2381283ac45010c3,
     0xcc29c480a8802996121d28181611112600ce8,
     0x16c5208728860590c850c27025620a90419805,
     0x18a28d02498e03ad04328430150732563100a4,
     0x14c484e5308605248b099032804a5a02931005,
     0x18b11d265048012ca11a50720169504a8180e6,
     0x14c484e5308605248b09905180ca5a0a910083,
     0xcc288ea4048010d61494864016209123300e8,
     0x14c4902538d004096748c2a2816a490e230023,
     0x18b494e41206051167494620204b504a720128,
     0x10c3a84b0988010d613a4a8501662854338109,
     0x66628482840941c69598a2201695184719401,
     0x1024ace4098a010d016296728163204e2480a6,
     0xc53b1241280b4acc8110672816628d4238109,
     0x1825a0a909c8040967484aa2016a488a720101,
     0x62621470aca032d2538c20410a32216251c20,
     0x6c3284909ca010d61311253812740563300a4,
     0x14c494471840420d2558446400673244859420,
     0x102628e40980552c69320e4101695048830062,
     0xab224c201c6820d4560829381642a04919c20,
     0x12a6050721460488c858c27281695144438023,
     0x18b494e6188043ac86428451812742c4430061,
     0xcc2a8e8090404996809ca4101283916200cc5,
     0x14c484c51a0e03a166095235006a5944941807,
     0xcc2854940c803a1660952a180ea584c9180a4,
     0xcc288e85048010d61490a6401620a4c818085,
     0x1893956a0904052c29394620216950cc241420,
     0xe2628c90948010d01590a938169504c718085]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_0_14 : Solved 10 3 false (complete 4 6 [534,774,664,480]) := by
  apply validated
    [0xa2411630a4e042d21394620198b5204628c20,
     0x8c19546408091892b204e540168488c438460,
     0x623258a0a0a032ca13a46402163228e241820,
     0x1895984808ca052c2928ce20116321d4811820,
     0xcc3a8a90906020d0558449381684848728043,
     0xa45a049184e0330a750448201220ad03280c7,
     0x6462045504e02ac8648827181642a44819801,
     0xc5628244080332c653a542201695186711401,
     0x12b4146409c022910662862381632214232401,
     0x10761446504803acc818829280e20acc918085]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_0_15 : Solved 10 3 false (complete 4 6 [537,774,664,480]) := by
  apply validated
    [0x10b3a42a2186032c2828d440258b520a138c80,
     0x18b488e30a0a012ca11a9072012742c8130043,
     0x189584c8110a012cc30a1472816a490e311801,
     0x18b2a04a384802acc122548181620a8e9200a6,
     0x12c5050711480524cb0a085181642a428180c7,
     0xec404c550c8041c890acc3281684984728c04,
     0xcc284e850c8031d65091091816638d2512001,
     0xac22907584601896430528015674154412420,
     0x18b49462320e05116748ca20216732829180a4,
     0x1875a4464048012ce1190a93016a48ca2020e6,
     0x18958462418a052ca938464300ea58cc911401,
     0x4c0a06451807399681952a1016848c24380c5,
     0x18b124e65048032d25384604116951ca811020,
     0xa40a1671a8093b106190aa1012522d0600c41,
     0xc7628a9204401206159d26201620a4a4400e6]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_0_16 : Solved 10 3 false (complete 4 6 [540,774,664,480]) := by
  apply validated
    [0x1845a4281980241d644986a101642a847024c8,
     0x18b488e30a0a0415674848250169504c818085,
     0x10c3a882594c032c653a9220216a484a238083,
     0x1670a468310055b0ca1a1251012b50505180c7,
     0x18b4982221d0050969284672016838d4221805,
     0x14961822414801ac82305282816730d4811401,
     0xaa230c74846018964484a6401694186501c22,
     0x1882896a384805246b320222816950ce4100a6,
     0x18b11d2a3048032d253902340169504a3400e6,
     0x149614e81100332c672a1222016951c6540022,
     0x18b32422410a01a082584ea301653214411c01,
     0x18b090e9194064ad4829026181634154411c20,
     0x12a61907284605894641027481620a903300a4,
     0x6a3888c484c05a543090472812822cc700c41,
     0x189514624180752d25384c34010b1a4ea28820]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_0_17 : Solved 10 3 false (complete 4 6 [549,774,664,480]) := by
  apply validated
    [0x18750c88308a022c6728520119073256221403,
     0x16c3a544198405a54709466009251216620027,
     0x18b49cc20a0804ad48098651016540946200e1,
     0x1862a9620a08052d2309ca600963428c222420,
     0x18b48446391004ad4641027181651290620407,
     0x14c3212409c40290cb08d22381652284730109]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_0_18 : Solved 10 3 false (complete 4 6 [550,774,664,480]) := by
  apply validated
    [0x18b2a12209c804ad48218230156512146204e0,
     0x14933168094605a54509c662008b30c29500e8]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_0_19 : Solved 10 3 false (complete 4 6 [561,774,664,480]) := by
  apply validated
    [0x14c4882329c8041d64488ca015621a90131480,
     0xc929d68090404a881430c7181684948138043,
     0x16c5148640c405982851483025620a90618085,
     0x1495948640c404ac264106011d821ad2139406,
     0x14c4948638c40314293ac83021620a90330085,
     0xc929c485848010d8a098e828162098e918085,
     0x18b50823418a012c61494c4380454ac2430107,
     0x18b498e50a0603ad0132883281652290130062,
     0x14c484e2198a0508eb48464300620a50b280e6,
     0x1865a127284602ac4921c011a12a5a0c311420,
     0x645882549c082306a29d06101620992718085,
     0xac2250a38c403156939022021652290130062,
     0x14c494c438c40314293ac83021620a90330085,
     0x4b08ce4494062918a30ce810162098e918085,
     0xc7628a9204401206159d26201620a504280c7,
     0xec3054249480508ab484672016a49cc119404,
     0xec30542490a03096728464480620ad48280e6,
     0xea0998548c042912b30ce8101695082728083,
     0x14c30522414803a1662052250169518a811001,
     0x16c51cc82846059c6a285001252532d0411c20,
     0x1845a448184c010cc15a505381642a54338022,
     0x1845a448184c052c89118e02a1641a54538820,
     0x18b2852a390603acc80a483281632254711801,
     0x12a6190720440120615a4e6201620a504280c7]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_0_20 : Solved 10 3 false (complete 4 6 [564,774,664,480]) := by
  apply validated
    [0x182598a70a48018969204ea301683a865004c2,
     0x189594c440807424ab38464301673288812420,
     0x1865a42828c4052ca748466201663a92520803,
     0x1865a42828c4052c88484c5181242a16311c01,
     0x189598a740460188cb20528281674286502422,
     0x1865a1272846052ce349422401620a905200c7,
     0x18b508283100512c6909cc8200c34956412020,
     0xac5110309c024a06b51ca4100c4285681812a,
     0x14c311230a0e020d653044a40169504c818085,
     0x6b2244a384a03a186508251816209cc918085,
     0x6762849304a052ca94044620169504c8180a4,
     0x184518271a50031d6428523501484aca720803,
     0x1835a428118a052c88484c51804848567200c5,
     0xac219474846010d2b090e82816848444380c5,
     0x16a6190548c402ad24184e0409653214411c01,
     0x16c51cc828460588ca22029381220ad03280c7,
     0x18458923404c052c8249cc02a1641a92728820,
     0x18458923404c010ccb0a125381642a92718022,
     0x641312b404c05890650485481663a92228064,
     0x12a0b10538c0432d0522829180a32216911c20,
     0x149594e2410034998851482581652212700c41,
     0x14961cc82846012c69094e0218e32196911420,
     0x1895982241480508eb484a4300e62a96911001,
     0x18b125072846050969384a40196321d4811820,
     0x1835a4c41200742c69398a22016a498e518022,
     0x18911d6a284604256708ca6010a32296911c20]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_0_21 : Solved 10 3 false (complete 4 6 [568,774,664,480]) := by
  apply validated
    [0x14c4982538c8041c8b484c3280ea598a911003,
     0x14961c283106042c69384a2200a32250b11c01,
     0x18550ce4124081892b21c26400e9418ab11020,
     0x1875a4483048052c8940826181653054301d09,
     0x1855a12438803188cb22428280cb5150412420,
     0x16a38c44484c0230a34044a3812522d0600c41,
     0xa65a4833840222865624c7101620a0e9200a6,
     0xac5110718402228662a568100620ad0a280c7,
     0x18a498e3284021888b428272810b29d2a11020]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_0_22 : Solved 10 3 false (complete 4 6 [519,788,664,480]) := by
  apply validated
    [0x109604ea2186032ca709128181620a4e518104,
     0xaa5902c49c604a16119ca2200cb2a4e111003,
     0x18219d440a0c010d61391283004b0a466380a4,
     0x8760d4832c4031cab091230290b504e3200a6]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_0_23 : Solved 10 3 false (complete 4 6 [523,788,664,480]) := by
  apply validated
    [0x18742c69314404a16309ca0208ab224c140c02,
     0x10219d840a8c04a16329c260106b12486404a0,
     0xc26152b0a08052561220c7181620954720109,
     0x189584c8110a010ceb0a486501683a84628c04,
     0xa84918a384604a16121c432804b0a466380a4,
     0x185504e41240829961228e91812b520c311420,
     0x10c484ea31060315670910918161124e500d04,
     0x16c504c828c4041567090ca1804942c2721805,
     0xa8511893846052d2309c850092522d0238c20,
     0x12c419445844022d030a8c9100e6289641a401]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_0_24 : Solved 10 3 false (complete 4 6 [526,788,664,480]) := by
  apply validated
    [0x18a3942821840218a359c29100a65a48138c02,
     0x185229033244052d2519c20209433256241401,
     0x189598682880452c67484a2401232216511c20,
     0x18a1a0a2498e05246b2a0e20192b50505180e6,
     0x164309471a4085b06a414c2381695048830043,
     0xeb488ca194045b06a418a2480c4285681812a,
     0x109610eb30c405a0ca18525008e532d2410141,
     0x1885942a3904021523584e8101653214448801,
     0x18b324671148042ce928d42011674054620043,
     0x16c504a830c045a0aa19d26101683854618085,
     0x14c484c828c043a1661a4aa101642854718109,
     0x14c498681140420d6728449301241a16538820,
     0x1893ac2550c801888b304e5481683854620043,
     0x18838544118055256538d06100cb49caa10064,
     0x187125665048052d2309ca0119241a16229c20]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_0_25 : Solved 10 3 false (complete 4 6 [531,788,664,480]) := by
  apply validated
    [0x18a2a02719002220ab19d22500831156149c06,
     0x12c5206728804590c8514624812838d6501822,
     0x18350502218e010ccb09d255012b520c219404,
     0x189584c2410052994122d09181642a90311c20,
     0x149604c828c4032ce5091281804742c2931005,
     0x18b184e2494c012c6809944481674284619404,
     0x18b184e2494062a8c122d28181683a86511820,
     0x12c5208728803590c8514624816a49461020e6,
     0x18a184e2414c03a08b30523501484aca711003,
     0x1835050221cc01ac49204a6400620912b30107,
     0x14c484a2390032150b1a4c710163228c238109,
     0x1845a448184c052ca749022400e20996348085,
     0x188115474848042d2721825181494156710064,
     0x16449845184e0230654082a380a63ac820212a,
     0x149604e828c403acc80a4851804742c2931005]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_0_26 : Solved 10 3 false (complete 4 6 [534,788,664,480]) := by
  apply validated
    [0x14c49c8612003425653a862201674282430043,
     0xab49c8a08c025b06a418a2481695144641001,
     0x1875142640c804244b384c3280e94182b19404,
     0x18a41827114802992b204e8180c83956910083,
     0x18b184e2494064092b38464301674286512420,
     0x18a41867114043a1643092a281063a56510083,
     0x18b1150a38480509692a027200eb504c918085,
     0x14c498681140420d6728829301241a16728820,
     0x18a41827114801888b30525400aa59882480e8,
     0x14c3a4a8208033a0cb22445501662854338109,
     0x18b48ce231005320e51a562201260ad0228083,
     0x149608e82846022c6549822401241ad02280c7]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_0_27 : Solved 10 3 false (complete 4 6 [538,788,664,480]) := by
  apply validated
    [0x1875a428310602ac49204e3400e84982b28c04,
     0x1865a42828860189672052a301641a8c2480e8,
     0x18350502218072acc9205071814942ca711020,
     0x14c484c222007225651a9071016a49c2330085,
     0x14c49448304804096938c24300620ad0a280c7,
     0x696184a404a032ca709069008a41a16938820,
     0x14961c864080342d253a843201620a8a8200c7,
     0x14c29d24404402992409d681816950ca2400c7,
     0x12c5150620440298e450569181630a4e2200a6,
     0x1063ad255046062d24094e2181660a90228064,
     0x16861547204405a92121ca30190b29c4651020,
     0x14961ca4404402a0c409d6a181020acea200c5,
     0xc3620a24ac0a20ca859c4a481683a8a610064]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_0_28 : Solved 10 3 false (complete 4 6 [540,788,664,480]) := by
  apply validated
    [0x6b12487504a031587510291816418522300e8,
     0xcc388ab484805a92309047281660a90028864,
     0x149608c8184a0218a30892b401260ad0028864]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_0_29 : Solved 10 3 false (complete 4 6 [547,788,664,480]) := by
  apply validated
    [0x189410aa09c601888b49c26028ab490c8104e0,
     0x6b6082a418a0424e1590a6181633214510121,
     0x1662844939060525650a0e33012c3290511003,
     0x188590a938460298e122d2a1812b0a0c218085]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_0_30 : Solved 10 3 false (complete 4 6 [550,788,664,480]) := by
  apply validated
    [0x18a48c87088a018889584e5400eb120c151005,
     0x18259cc30a4a0298e4585281808b4986801c22,
     0x16950828310605248c305033806b4904839406,
     0x1484882c394804256728443300ab49c8a12001,
     0x12311d0b204c062d24384433010b49caa10064,
     0x694082b29c064a14361cc5101643054718109,
     0x18b118aa404803a50658823281662054338109,
     0x16762546208055a92508ce8301661a9022a420,
     0x6922c46404072150362547101684844728083,
     0x6432445585003b106508251816209cc918085,
     0x1024ace4098052150362547101684844728064]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_0_31 : Solved 10 3 false (complete 4 6 [554,788,664,480]) := by
  apply validated
    [0x18b490ea2886022ca9184e6008684882b39406,
     0x18a58828310604a06b284e2300cb494ea20803,
     0x1873082a4148042567284623010b48cea11401,
     0x189114ca4048052d27090c51014732d2510064,
     0x18322d42404c052d2309c85101260ad0228064,
     0xec594c9204401888b484c5400cb4144950083,
     0x18a38c88118051896921c2628065209663a420,
     0x1484882c394802996448468101683054719404,
     0x1873082a4148042567204c51010b494ea10083,
     0x18750c483048052d26204e8100cb51ca910064,
     0xe85198928c404092b394240196730c8901441,
     0x18b325055046042d23384a0119653290411c20,
     0x16850c49204c02998450448180e112cc900c85,
     0x16850c49204c02998450828180e112cc900c85,
     0x18850c8711406314874ac434006922c45400c7,
     0x18a414c92080352c67484a2400a32192b12020,
     0x696184a404a022c65308293812838563018a4,
     0x16312924404c05b14640464281643094718109,
     0x189598a8204403ac6640542280a41ace250128,
     0x14c29d24404402a8c40a568180620ad48280e6,
     0x10c514eb304602a4c458502180620a50b280e6]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_0_32 : Solved 10 3 false (complete 4 6 [556,788,664,480]) := by
  apply validated
    [0x18850827194c02988b484e3400cb514e911003,
     0x1484948c3846042567184c5008ab49c8a12020,
     0xe851989284604092b39424301673106901422,
     0x18430945185002acc920827180a63906b48022,
     0x6c128c8584a03156741029181683854618085,
     0x18958868304804a96820466008eb1a4c450820]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_0_33 : Solved 10 3 false (complete 4 6 [562,788,664,480]) := by
  apply validated
    [0x14961c2828c403acc940485180474056931005,
     0x14961cc820803410eb49862501683a86501822,
     0x18b494c4120072ad2722822180652096732420,
     0x16c2a8293906050968484a6201652242330107,
     0x6a11987484a040969384a40196a498a811020,
     0x166209433a4083b0c822d424816a490a2020e6,
     0x18a418a7110033a1643092a281063a56510064,
     0x18559d262044032c4538509200620a50b280c7,
     0x18b498a720440114680916a381620a906180a4,
     0xc7628a920440308e55a029201620a503280c7,
     0x14c490a338402425633a8c5101620a8c8180a4,
     0x1863916548460424eb11823201670a923300a4,
     0xe64314b284604ac28180a6391662a54711020]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_0_34 : Solved 10 3 false (complete 4 6 [564,788,664,480]) := by
  apply validated
    [0x16c128a9384804092b384a4019632212511c20,
     0x835950a118074b144414c2381652250600c41,
     0x18959828194044a0ea22c66101672254330022]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_0_35 : Solved 10 3 false (complete 4 6 [568,788,664,480]) := by
  apply validated
    [0x14c49065384022216519d2a1016a49048280e6,
     0x167514883080322d232a027300e62a98911020,
     0x10b490e32840241ccc22825181632a92411c20]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_0_36 : Solved 10 3 false (complete 4 6 [519,792,664,480]) := by
  apply validated
    [0xc26152b0a08052561220c7181652054718109,
     0x1895944750480489683048029d494116730c20]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_0_37 : Solved 10 3 false (complete 4 6 [534,792,664,480]) := by
  apply validated
    [0x1875a42a3106052ce4484c5181674282620043,
     0x18a185022180729969204e8181484aca711020,
     0x18a4182548c0241d2459825180cb51ca911020,
     0x18b414493848051569090670096740d4430820,
     0x106391855046041d69284c41812b20503280c7,
     0x14559d262044062d46120232804b28526200e8,
     0x18759123304023a166128232806a4984b41420,
     0x185325682080352d243a04628045584e450128]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_0_38 : Solved 10 3 false (complete 4 6 [540,792,664,480]) := by
  apply validated
    [0xa849167184025b14519904101643094728109]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_0_39 : Solved 10 3 false (complete 4 6 [550,792,664,480]) := by
  apply validated
    [0x695082c418a02988b48468100eb484ca20803,
     0x1895882a3948039963484a2201041a4eb11801,
     0x189590aa3846039969184a20110419d2b11820,
     0x16a40c47484a02b0c450828181632194201d09,
     0x18532d482080352d26220472804b3102a38109,
     0x6622445585005b06a304482816848c40390a6]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_0_40 : Solved 10 3 false (complete 4 6 [564,792,664,480]) := by
  apply validated
    [0x18b49486408032a4cb22022181241a16229c20,
     0x16551d06208035250c21c462804b38469300a4,
     0x18a5a0c92044041d69090c20152b19d0411820]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_0_41 : Solved 10 3 false (complete 4 6 [568,792,664,480]) := by
  apply validated []
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_0_42 : Solved 10 3 false (complete 4 6 [771,780,720,480]) := by
  apply validated
    [0x18242ca149c805a92121c66100eb428c119005,
     0x4c5852741480525660a0833804b2a82821807,
     0x18b484e540c404ad4808cc4100665944742809,
     0x18311d44484c052d2309cc50092b3290228c20,
     0x18522d2640c402146b3a440429225850429c06,
     0x18440d4549c4052d2709462018eb520c320041,
     0x16c4114648460110613a96930164494e302022,
     0xab6110a3846052d2509c680110b228e219820,
     0x1093918b30860588c850485025694282628c04,
     0x16c38549310604ad48090c33816448c2532007,
     0x18b490c7404604ad4809885101670994818085,
     0x1884acc728c40424e3584a6009671a14510121,
     0x4c5046449cc01888b485053816849ca3008c1,
     0x14c3052828c401888b384c548169428c1180a4,
     0x18b49862404a04ad480988301c8a3ac6911820,
     0x4c58528310054a90122cc7181664154248c20,
     0xc742ca4488035312119c85101271a16628820,
     0x149430c53846022ca119d26100e55992418022,
     0x4b4046449cc01888c404ea3016849c65008c1,
     0x14c3052828c02290cb48d07101694282618085,
     0x1844ac43404c04ad4140c861016a3a440198a4]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_0_43 : Solved 10 3 false (complete 4 6 [778,780,720,480]) := by
  apply validated
    [0x1875a426510402912359c28100ab5188140c02,
     0x18542c2449c6052d24384a6180ea5a4c1180a4,
     0x1495988838c404ac244184029d8a4ac2728c04,
     0x10461d4332c4052d2128d07018ea5a4c3100a4,
     0x187591262886031d6828d42011662a86801041,
     0x14c484e3114042150b19927101694282620062,
     0x14c484e3114062992b21c2818169428a239020,
     0x1853290448c4022c6549c40320434902b32007,
     0x1842a9034984052d2519c012092b3290228c01,
     0x109530e4308034ad0309887101693288838820,
     0xc55a4e4408604b10a28ce20116428ce901841,
     0x18932c681140452d2339446201673214228083,
     0x8a60cc911c084ad44418e22816a0a4a700864,
     0xe31194c484a0424eb090c3015235910229c20,
     0x18b49c22414804acca40485100e532d2410141,
     0x18a4142238c801888b405464810629d2b11003,
     0x149430223948050969384a44016440d4611c01,
     0x18b49862404a04ad48204e6180ea0acc918085,
     0xec59862484a0525660a0a41010b0a8e510083,
     0x149430853880342d2538483301271a16628820,
     0x1465a485408034a86c414463816208d2730085,
     0x183228222a0e032ce5484881810759924100a1,
     0x18b2a422390604ad48284e61816341142380a6,
     0xa8610c75046052d26204e81016629c2920062,
     0x18b49c22414804ac6a404c22816951828180a4,
     0x1074998b284604ac4441827281620a903280c7,
     0xa462843484e04ad4440446181690a8a700864,
     0xa462843484e04ad4440826181690a8a700864,
     0x4360549394065894728509200ca4aca241020,
     0x149614e8208033acca41045481683a823300a4,
     0x12b1850511c0620cac4082a380c41956a40820,
     0x18b49c8330402218a359d491010b0a8e4100a6,
     0xc9530a8204403ad06089232812809d63300a4,
     0x10762886184024ad4341c86101690a8e4100a6,
     0x18b49c83284025212359c86101690a8a710083,
     0x18312567504a052d25104e32016922848280e6]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_0_44 : Solved 10 3 false (complete 4 6 [780,780,720,480]) := by
  apply validated
    [0x18932c681140452d2339444301673214228083,
     0x18758d2611005315643a542401662a82801062,
     0x18b3a4223106029cc458523501634114229c06,
     0x149430853846042d27184c5009654194411c20,
     0x14c48cc711005315643a542401652290600c41,
     0x18b49423418073a50620cab100665944702928]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_0_45 : Solved 10 3 false (complete 4 6 [774,792,720,480]) := by
  apply validated
    [0x18b32467288043ad043284328169428c120062,
     0x14c32427288601896620528281274196311401,
     0x16c514493848030967285492016218525300e8,
     0x4c484cb410053a12b30823280cb2a90412420,
     0x12c42827114801896720526401683a46131005,
     0xcc3942850c80188eb204c54816218525400c7,
     0x4b28526220072918a30ce8100821852b300e8,
     0xe84b0ca28c4042d27194260116449423400c7,
     0x149430872880342d2719424301671994811420,
     0x6a43049384a029cc458449180e65942901062,
     0x6b51049384a05b14640825181682a46720022,
     0x18b484e540c042acc82282918169428a711020,
     0x16a41849184a0230654044a381653114800c41,
     0x14c1a42221cc018889584e83004849c2b200c5,
     0x1894116a304601ac44484e60216a1a4e512020,
     0x164309453a40842927610a23012859c62018a4,
     0x1894116a3046042d2708ca60116a1a4e411820,
     0xac5a4833840221ca35994910062584e550128,
     0x14c1952241807214695984740169428a610064,
     0xec32d23284023a16612823281683954911020]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_0_46 : Solved 10 3 false (complete 4 6 [780,792,720,480]) := by
  apply validated
    [0x10c49c2a310601896620525401641952710101,
     0x12c4282728c022916830d491016849c23300a4,
     0x18859c4a304804244b394243004a584e9200a6,
     0x6b51049284e05b148208261816409523018e8,
     0x149430a7204403096728509200c2285682012a,
     0x14c3a4861840241d2b19945101621854728109,
     0x1063958a204405a8c40a4e2020eb1990249420,
     0x1262ad07204403b1060a8a41006248568280e6,
     0x18b494e8204401ac4a220272804a584e9200a6,
     0x186395692044041d2b098820152b1a0a411c20]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_0_47 : Solved 10 3 false (complete 4 6 [788,792,720,480]) := by
  apply validated
    [0x16a624883046022d251a0223816428523300e8,
     0x16c42882394065a543390a2300895a06a30022,
     0x12a6208728803324eb2a0432016218527200c5,
     0x12b11103394064a14c21c462816942882380c5,
     0x18959ca8204405250b21c251816240544380c5,
     0x12c5a0c72080341d2b098831016819d4411820]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_0_48 : Solved 10 3 false (complete 4 6 [792,792,720,480]) := by
  apply validated
    [0xa65912718402230aa1a4c8101683a42620062]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_0_49 : Solved 10 3 false (complete 4 6 [774,808,720,480]) := by
  apply validated
    [0x18a4990409c4042487584623014559126100e8,
     0x6c12c27494c04a96830445181682854720803,
     0x1871182a4948052ce9204c5101484956710083,
     0x1871984a484a052cc9204e8100c83aca910064,
     0x832ad22320e01314119506011674192311401,
     0x1833aca2428094ad44418472816a3a4c218085,
     0xac49147404602996921c28181695202618085,
     0x18b12427198a04ad0a304a4101674054620043,
     0x1625052621c085b0ea28d09101652094648107,
     0x16c41944484401106149d66021644950311820,
     0xc7628a82044012c6132488015674192219420,
     0x1632a8c23a4084a90560ce22004a5a427200a6,
     0x1884aca71100342ce3494c22016a3a4c328022,
     0x1834ac22418a04ad46404851810759941180a4,
     0x14b611283046042d27184a6011681a48711820,
     0xa63ac8348402228a3624c71016248504280c7,
     0x14c2a4c72080310d6709125301274196311420,
     0xac590c748460424eb304640096619d2512020,
     0x12c1a90511c0641d23598a2201683a4c518022,
     0x18a49102394062146959847400e95a0c510064]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_0_50 : Solved 10 3 false (complete 4 6 [780,808,720,480]) := by
  apply validated
    [0x18311028518e029964405434806b2184a3a408,
     0x183208aa404c042567184c5008891aca811c20,
     0xa621c6b48440431693844328169184a8100e6,
     0x18951868284024a90b198e51004b2046930107,
     0x183228c249c084a90b28ce22004b20469300e8,
     0x16a28cc911c0853169394823006b2a84032507,
     0x8c51468118072146b49847401674192228064,
     0xac4288338402429271acc51006258548280e6,
     0x189514e82080352568204c2180ab1988911c20,
     0x14c41126184024a90b20ce51004848567200a6]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_0_51 : Solved 10 3 false (complete 4 6 [788,808,720,480]) := by
  apply validated
    [0x4b628293948018889584e83012b1a086100a1,
     0x18a4902538c025256830c22200ab1988a12020,
     0x18741945184023a0cb0a4a4100eb4990219420,
     0x14b2a4883080361ca35a029501274196311420,
     0xab628893846041d23598222812b1202618085,
     0x6942c4a384a04b14820446180c55914800c41,
     0x18a494e4408032996722422180e34192259420,
     0x1884aca72080322c692a0473006258548280c7,
     0xcb3a4aa2080352d89390462816240524380c5,
     0xcc514e81100320cab488c7401674192510064]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_0_52 : Solved 10 3 false (complete 4 6 [792,808,720,480]) := by
  apply validated
    [0xa86114718402214cb1a8e91006b12828280c7]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_0_53 : Solved 10 3 false (complete 4 6 [804,808,720,480]) := by
  apply validated
    [0xc75148c484603a50b30c222016248503300a4,
     0x10959cc2010a34ad4c418a41016920468280e6,
     0x6a58829394065a989390a31012b38503300a4,
     0x12a620c119404394cb4106a10169320e328022,
     0x12a62086184023a50530d64101681a447200a6,
     0x12c5a0e6208031a48b120a63806258548280c7]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_0_54 : Solved 10 3 false (complete 4 6 [808,808,720,480]) := by
  apply validated
    [0xac591271840231d6828d44101665212510064]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_0_55 : Solved 10 3 false (complete 4 6 [780,816,720,480]) := by
  apply validated
    [0x12c5202b3106042563384a4301674192128c04,
     0x1672a886488033a18a30864280821856930107,
     0x189415672080342567090a3101665152711020,
     0x149430a72044030967285092016250527200c5,
     0xe62ac8918402430e9199451012258503300a4,
     0xc9615682080352d27204a3101663954811020,
     0xc76154911003320eb2a443201691a044380c5]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_0_56 : Solved 10 3 false (complete 4 6 [792,816,720,480]) := by
  apply validated
    [0xcc5a4a81100320cab3894940169328e510064]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_0_57 : Solved 10 3 false (complete 4 6 [808,816,720,480]) := by
  apply validated
    [0x16762546208035250b39443201691a024380c5]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_0_58 : Solved 10 3 false (complete 4 6 [816,816,720,480]) := by
  apply validated []
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_0_59 : Solved 10 3 false (complete 4 6 [900,840,720,480]) := by
  apply validated
    [0x1693a0243080510d8a0a0c7280a32196249c20,
     0x18b31c2928c403ad48304451816250d0131005,
     0x18b31c2928c024ad4640c85101275a02618085,
     0x1434b0a24180752c8549c4640169428c218085,
     0x16c524271148022d4328502381681a4a7100c1,
     0xc72902b48c0251ccc48ca4101275a04618085,
     0x16941c241180510d8a0a0e6280a3311623a420,
     0x14762486184024a90b094e4101683994219420,
     0x168628a7208032906b3a44a4004b4a827200a6,
     0x1485a4871140662d4820826180eb20cc928820,
     0x183228222a0e041d2658485180eb4a0c4100a1,
     0x187508a6484805256830c22200c941cab10064,
     0x147624a6184023a0c90aca4101683994219420,
     0xcc29d4920440298e822c2a18162484e3200a6,
     0x1863a88540460290c35a4224004b20c29300e8,
     0x6a22c49284e04a98820446181662912800c41,
     0x18621d6a1200920cab488c7401684a8c228064,
     0x12c5a086184024a90b190e51016810547200a6,
     0x18a2a462320074ad48204c3100855a86612020]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_0_60 : Solved 10 3 false (complete 4 6 [904,840,720,480]) := by
  apply validated
    [0x18b424a23848012d430a085381675202618085,
     0x189598682840231c482ac2a201684a8c219420,
     0x12742c66110052918351c484810b31d2228064,
     0x16c515072044012d0a094e4019684a8a711020]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_0_61 : Solved 10 3 false (complete 4 6 [904,848,720,480]) := by
  apply validated
    [0xac19102504e018969204c7014c428d2b12020,
     0x18b31527208033ad0a30c44281674282620062,
     0x1895a086184024a0ea19965100485a827200a6,
     0x12742ca6110035a869289073010c524e510064]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_0_62 : Solved 10 3 false (complete 4 6 [912,848,720,480]) := by
  apply validated
    [0x16c520a7110033256a2a043201683a84618085]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_0_63 : Solved 10 3 false (complete 4 6 [774,792,736,480]) := by
  apply validated
    [0x18b49868094023ad46404622816651ca249020,
     0x18b4142938c803ad4830445181675190119404,
     0x1864942a410603ad4640482281074acc311401,
     0x1864944a404803ad4641025181074acc218085,
     0xe83098a284603a56830823281621a424380c5]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_0_64 : Solved 10 3 false (complete 4 6 [788,792,736,480]) := by
  apply validated
    [0x1874182550c801ac49204e8300624902b41807,
     0xa460d02504e04ad4341822281681a8e2200a6,
     0x12c59905204403a0c90aca41004b40547200c5,
     0x16c5188249c084ac8a4144638168488e3200a6,
     0x189520472846052d25384640092b1a14411820,
     0x1692090329c0653169390a2301075992201483,
     0xc751584488032acca22022181641a4a232020,
     0x1863aca9208032146b3a8494016240547200a6,
     0x1863a8a9208034a90b21c453004b48465400e6,
     0x10c514e6110033990b2a443201273216228083]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_0_65 : Solved 10 3 false (complete 4 6 [792,792,736,480]) := by
  apply validated
    [0x18639569208032146b3a8494016242827200a6]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_0_66 : Solved 10 3 false (complete 4 6 [904,848,736,480]) := by
  apply validated
    [0x18419502504e022cc51a422401495990228083,
     0x16c41547208034ad4830c442816220c29300e8,
     0x14c4aca7204404a962414262016242427200a6,
     0x18a4ace6208033a0cb494432004b4a024380c5]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_0_67 : Solved 10 3 false (complete 4 6 [912,848,736,480]) := by
  apply validated
    [0x16c41d46208034ad48308a41816248c28280c7]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_0_68 : Solved 10 3 false (complete 4 6 [912,864,736,480]) := by
  apply validated
    [0x18759925110033a12b308a4181674a90510064]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_0_69 : Solved 10 3 false (complete 4 6 [928,864,736,480]) := by
  apply validated
    [0x10b3a9251848062ce930443201684a8e511001]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_0 : Solved 10 3 false (complete 4 10 []) := by
  refine join (d := 4) (c := 6) (i := 4)
    [[523,531,540,480],
      [526,531,540,480],
      [531,531,540,480],
      [519,538,540,480],
      [531,538,540,480],
      [533,538,540,480],
      [534,538,540,480],
      [537,538,540,480],
      [538,538,540,480],
      [531,540,540,480],
      [538,540,540,480],
      [540,540,540,480],
      [519,774,664,480],
      [533,774,664,480],
      [534,774,664,480],
      [537,774,664,480],
      [540,774,664,480],
      [549,774,664,480],
      [550,774,664,480],
      [561,774,664,480],
      [564,774,664,480],
      [568,774,664,480],
      [519,788,664,480],
      [523,788,664,480],
      [526,788,664,480],
      [531,788,664,480],
      [534,788,664,480],
      [538,788,664,480],
      [540,788,664,480],
      [547,788,664,480],
      [550,788,664,480],
      [554,788,664,480],
      [556,788,664,480],
      [562,788,664,480],
      [564,788,664,480],
      [568,788,664,480],
      [519,792,664,480],
      [534,792,664,480],
      [540,792,664,480],
      [550,792,664,480],
      [564,792,664,480],
      [568,792,664,480],
      [771,780,720,480],
      [778,780,720,480],
      [780,780,720,480],
      [774,792,720,480],
      [780,792,720,480],
      [788,792,720,480],
      [792,792,720,480],
      [774,808,720,480],
      [780,808,720,480],
      [788,808,720,480],
      [792,808,720,480],
      [804,808,720,480],
      [808,808,720,480],
      [780,816,720,480],
      [792,816,720,480],
      [808,816,720,480],
      [816,816,720,480],
      [900,840,720,480],
      [904,840,720,480],
      [904,848,720,480],
      [912,848,720,480],
      [774,792,736,480],
      [788,792,736,480],
      [792,792,736,480],
      [904,848,736,480],
      [912,848,736,480],
      [912,864,736,480],
      [928,864,736,480]] (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨w10_4_3_0_0,w10_4_3_0_1,w10_4_3_0_2,w10_4_3_0_3,w10_4_3_0_4,
    w10_4_3_0_5,w10_4_3_0_6,w10_4_3_0_7,w10_4_3_0_8,w10_4_3_0_9,
    w10_4_3_0_10,w10_4_3_0_11,w10_4_3_0_12,w10_4_3_0_13,w10_4_3_0_14,
    w10_4_3_0_15,w10_4_3_0_16,w10_4_3_0_17,w10_4_3_0_18,w10_4_3_0_19,
    w10_4_3_0_20,w10_4_3_0_21,w10_4_3_0_22,w10_4_3_0_23,w10_4_3_0_24,
    w10_4_3_0_25,w10_4_3_0_26,w10_4_3_0_27,w10_4_3_0_28,w10_4_3_0_29,
    w10_4_3_0_30,w10_4_3_0_31,w10_4_3_0_32,w10_4_3_0_33,w10_4_3_0_34,
    w10_4_3_0_35,w10_4_3_0_36,w10_4_3_0_37,w10_4_3_0_38,w10_4_3_0_39,
    w10_4_3_0_40,w10_4_3_0_41,w10_4_3_0_42,w10_4_3_0_43,w10_4_3_0_44,
    w10_4_3_0_45,w10_4_3_0_46,w10_4_3_0_47,w10_4_3_0_48,w10_4_3_0_49,
    w10_4_3_0_50,w10_4_3_0_51,w10_4_3_0_52,w10_4_3_0_53,w10_4_3_0_54,
    w10_4_3_0_55,w10_4_3_0_56,w10_4_3_0_57,w10_4_3_0_58,w10_4_3_0_59,
    w10_4_3_0_60,w10_4_3_0_61,w10_4_3_0_62,w10_4_3_0_63,w10_4_3_0_64,
    w10_4_3_0_65,w10_4_3_0_66,w10_4_3_0_67,w10_4_3_0_68,w10_4_3_0_69,by simp⟩

end RowScan

namespace RowScan

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w9_2_4_1_0 : Solved 9 4 true (complete 2 7 [288,192]) := by
  apply validated
    [0x1509504e4100043242219ca0024e12a064008053848900866,
     0x2907088a92000a410261812701521110c7180072050328806,
     0x1c8141526180070948a40cc00242239460310064888740405,
     0xd4929c44300093048329c0201c2932083014043052700865]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w9_2_4_1_1 : Solved 9 4 true (complete 2 7 [320,192]) := by
  apply validated
    [0x20460a4e328007484a219900008ea0a0a40180909067014c8,
     0x4aa4188302402494e1220c001429120c43800509cc91a004]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w9_2_4_1 : Solved 9 4 true (complete 2 9 []) := by
  refine join (d := 2) (c := 7) (i := 2)
    [[288,192],
      [320,192]] (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨w9_2_4_1_0,w9_2_4_1_1,by simp⟩

end RowScan

namespace RowScan

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_3_4_1_0 : Solved 10 4 true (complete 3 7 [524,560,448]) := by
  apply validated
    [0x5952441c23500860a563414e0428653092101d421912532001,
     0x1212a618e1200e50a862490c02214730c20114aa384c220109,
     0x5890749026280860ad4940ca04082551c830252228d0451c01,
     0x488c559028180a20ad4938c801a8c909c802888a11c6532009,
     0x2ad093846a201650990950c802a82339128018e21a50451801,
     0x588642a42a381690988538d402a84019909391222854640083,
     0x3894b498252008b09d2830d40094c41a928008282a844024c7,
     0x128e641424480a20ad2838c8030963224270146a09c8232009,
     0x42843090e9300ea2a462004865a50411ca051901598e911480,
     0x620a65082720125098ea40c800a8c819524008241a047500c5,
     0x2ad0748486181270aca321900508274186502503510e928022,
     0x598a92050a180c40a56838ca0494263a883021433152702022,
     0xace532123501420952430d000ad2a19ca20182351ca012124,
     0x490231216538168388a14a8802a8e12204030c44524e0098a3,
     0x12ce64848550168098654914038c442850a018650a04a39006,
     0x1ace848824300e90aca332900289434a0270114520923020e6,
     0x5088359521380860ac433a4a01a901300a43894740403208a6,
     0x1acc5110293816909ca41a14030c480a88501c2551069020e6,
     0x389495a02620143094c7410403a849204a0320263ac4901065,
     0x3892a5a0262006b0a4c72a8402254619c20414455112009d06,
     0x1acc50904a4008609d6a48ca01a925100e641141320e501062,
     0x19d6a090493014809cc5224401ad454182011101328e500c82,
     0x118a41ac27480860ad2a38ca04284600c8509d43310e902022,
     0x3254b39423400860ad2a39460428662002511d46114814a007,
     0x2852821d63018ab0a907190402886a3902930142310a848403,
     0x8d495a046200ea5a422298602a82830067208475148102126,
     0xac8340946480aa5a42220ce03204a28c0938543394c102504,
     0x288e832c29200e3091453244012564284e800d042a82601c43,
     0x29c682082a300ca0a0872a4404886b394280296910c8601ca8,
     0x58c450a9243814818562395203a8a900c22218ca10c8039509,
     0xa8cb29d034808a484a230d004116a11803384c85086538409,
     0x32c430a5072814638562494604094129c801a5412a0e400cc2,
     0x4ac6112147280c20ad0a2152038522328804154821440098e9,
     0x124a60906b401420a0a720c0922cca1200919ca15212611060,
     0x390430ad48301640a0ca19ca03a84501109199432212509802,
     0x408834ac27281640992a40ca00a8a331107009441840849cc5,
     0x4acc741424180e30ad2a310402254610103394292a88219c08,
     0xa8a611d692014408d0931ca058c49384a05184a320e418409,
     0x32c4418527014a851c2620d20090eb124a30194110d0639480,
     0x125070906b300e15a4662140a2184a484e51814821c6600829]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_3_4_1_1 : Solved 10 4 true (complete 3 7 [552,560,448]) := by
  apply validated
    [0x50907598814808b0992828d40415461248301d420a0e530083,
     0x1190758c29280680ac8a29c4022546105030154800c81118a7,
     0x59c6248544300680ac8551c40325482082501d41418a900c82,
     0x22d492a026180c90ac8552060288e3520060906a28027120c9,
     0x5106258527280860ad09394600a8c34008728943410a7004c2,
     0x3ac6441542018c95a0851894051824400674882951cc400868,
     0x5a48509948180650ad2838880325480944301c6a2844601d09,
     0x410620a4ab380c40ad2a394603a8454008119941400a730c82,
     0x2ad2a088c8200660a902494e042c462014909d432212730402,
     0x510620ad27280c40a909194e03ac4548081199451112141c06,
     0x956a124c82010b0a8a431c404054332480394273254301488,
     0x2ad093114201d241acc23a0a0128c94100508c275146402126,
     0x410a60a4eb181690988542860328682802411d43390a800522,
     0xa0e65944a201470986442440184cb41540124ca120e520409,
     0x5a12130864500eb20d261200a504e5220401a5040952a38860,
     0x221490aca71816409d282a8603a8454008309849510a1380c8,
     0xa0eb5188248144404c219520508a401d26404eb2290648803,
     0x4906b3214710023524a83804458523320a039087118aa40403,
     0x9d09129662002a28d00399240a56728d001114130867490a0,
     0x42ca449c46500e419542424060a56728d001114119cc828082,
     0x1a4e80ac82301270ac8530900198a15112800903518e501022,
     0x514835a126101613112811c0a0a865410e0119453906900826,
     0x410a609d2b18169090e642860428662802411ce3510c900502,
     0x42c623052501d6621d4910ca0310285006538944198e940405,
     0x48cc74148b100ab3a4401910612147218090948951c4328408,
     0x2a4e80ac46201630a4ea218402a143004c7111432212509802,
     0x2856a3a444019690a06431440414ca11c24480ca120e428409,
     0x121490acc72010a098674904059cc920440428ca20820414e9,
     0x48c22599050294740489314602ad272044a30028510a3300e9,
     0x3a4a40990b181680a464288e0414ca100643a46850445010c7,
     0x2ad2a0a0c220148090a63a46038829598801a06a280470a0c9,
     0x490225a0e51808942c2228ce009923128a8011065146020827,
     0x22c2231c69014815a4e33080a2a50a304672014121cc312500,
     0x49041520e51802b3292541c60095433a080124284acc301487,
     0x61c4159123300294288610ce00a888395220194119509380c2,
     0xad2a30c4828104584e9314600a86731520111462850400c47,
     0x59c222a50a180e25048831460098ab1112700d48090a618049,
     0x2054b418e3024c9590614004540c4a28524381212094831460,
     0x42d41310e910121598e4194082892a3902040c890a862320a0,
     0x12ca40986a401670992a209001a8a138128208895180208ce8,
     0xa54b110683010a09883388a008d64494e01214140ca9018e2,
     0x956a10c864012b09888188a008d443a4a0120263914302505,
     0x42ca449c46500ea5a48231408095433a480121411a0c728082,
     0x58ce6495420202a28ce64a0802082a2a0e01a4815892538d00]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_3_4_1_2 : Solved 10 4 true (complete 3 7 [560,560,448]) := by
  apply validated
    [0x1ace80a444301270ac8530d001a121590c70092609d0300885,
     0x3056a410a20242b2a843410c00a8e428d201214111c89194c0,
     0x59c620a9062002b490e3308a02082a3a0a01a4693a84530408,
     0x59c222a50a201442852b3a06040546195203914809cc518049,
     0x3902242d261808959823408054106b504453812230c0441ca1,
     0x5a0222a8c4480aa19c28490064044a39460498a14096a20ce0,
     0x58ca1424871006b4982411500284623a920310c3228e149402]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_3_4_1_3 : Solved 10 4 true (complete 3 7 [784,672,448]) := by
  apply validated
    [0x4288562427180c40a50a38ca01a8a121d2600941400a639062,
     0x12cc74046a280e90a8641190019d4121909009634950601c22,
     0x30d4b29d2410148184c54900248d64308e05206a29cc800829,
     0xa0835894728081428e610c095a0a71a4245008a3086828029,
     0x59c620a546201690a0a61114019501510c7009035152601c22,
     0x5a0832a54710141220e6194090a56829c60110e11a8c801482,
     0x310430ace9280e50a928218402ad23388280102650c054a087,
     0x22c2230d48014815a4e61880a39143414293014129cc322500,
     0xac6542447201660a127214601942a120c022448524c320407,
     0x48ca608964400c40a1672a860228461a020394465148040527,
     0x51c64595261016129d2a20c08224ca1010519d482086730029,
     0x598450a5482012538542220c01248b304e800d471882620128,
     0x1ac28110aa38028510a3389200956449c4a00d433a0a230024,
     0x8d6a49c822816440545498601a8293948011942220a9018e3,
     0x2ac413a48a01964404ea2986019925205481002832869200a7,
     0x4114b0986702569384ca21440184aa3a480120813886a49900,
     0x1ace80904930169090c7428602a423128e0410890a86601ca8,
     0x510225a506181430a0c5110090a0a72284600ca15a50239060,
     0x32c224a0e5181012a88718809590253a460521412a12221cc0,
     0x510c33a0a91004b490e13140358528208c050cc30a0ea28082,
     0x41143498a71008b488e50050309c6452046025630a50728082,
     0x58ca652124101470946802482228c138d20288a75a12120c06,
     0x128c70ac69280e409528518602a8471a020219654880732064,
     0x42c2229cc920162484e6514601a14511c09204614994501d02,
     0xad0930c4a280a70a8861890009867524a012169308e328028,
     0xa4ab20cc240147091693146040542310e048d44088c3400e5,
     0x199490896828168324241880a184a851c02218e12a8c241120,
     0x48cc5411671002559d232010a099444092500c444954708103,
     0x28d4b31127101671a42532802205464a06029d061154020c27,
     0x32d09090e5181640a1453a4602854749040418690a8a730048]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_3_4_1_4 : Solved 10 4 true (complete 3 7 [800,672,448]) := by
  apply validated
    [0x3214b094e91814709528110c032c8848c2029d015008629c62,
     0x42c22298e920162484ea314604046a3940249948090a700c49,
     0x4986b410e5100875852618808428642984049caa3a44401828,
     0x61ca41a142300c91ac27414020a48711468018a34094031c24,
     0x48ca60ac482002a42c893946030d412a0023a4e3504a642402]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_3_4_1_5 : Solved 10 4 true (complete 3 7 [800,704,448]) := by
  apply validated
    [0x4aca40a146180860a50758ca051428208e6025462012218507,
     0x2a0224906b3806a284e822402224cb12005185412a12411cc0,
     0x3a42b510c30212658d0a290401a8272a40222141290e818046,
     0x5a4c50a082380261a904289201850b5188011c6551c824a006,
     0x4144159d443002b3a46a3088051828208e048ca30a08a31c02]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_3_4_1_6 : Solved 10 4 true (complete 3 7 [832,704,448]) := by
  apply validated
    [0x5a0440a923300893854230d0042cc41012a19ca850c89100c7,
     0x20568518650254309902214e00ace450d06008a151cc440920]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_3_4_1 : Solved 10 4 true (complete 3 10 []) := by
  refine join (d := 3) (c := 7) (i := 3)
    [[524,560,448],
      [552,560,448],
      [560,560,448],
      [784,672,448],
      [800,672,448],
      [800,704,448],
      [832,704,448]] (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨w10_3_4_1_0,w10_3_4_1_1,w10_3_4_1_2,w10_3_4_1_3,w10_3_4_1_4,
    w10_3_4_1_5,w10_3_4_1_6,by simp⟩

end RowScan

namespace Zigzag

/-- Walk from i in the order i, i-1, i+1, i-2, i+2, ... modulo 2m. -/
def rank (m : ℕ) (i : Fin m) (x : Fin (2*m)) : ℕ :=
  if x.val < i.val then 2 * (i.val - x.val) - 1
  else if x.val < i.val + m then 2 * (x.val - i.val)
  else 2 * (i.val + 2*m - x.val) - 1

/-- The edge colour is half of the residue of x+y+1 modulo 2m, rounded down. -/
def colour (m : ℕ) (x y : Fin (2*m)) : Fin m :=
  ⟨if x.val + y.val + 1 < 2*m then (x.val + y.val + 1)/2
   else (x.val + y.val + 1 - 2*m)/2, by split <;> omega⟩

theorem uniqueRank (m : ℕ) (i : Fin m) (x y : Fin (2*m))
    (h : rank m i x = rank m i y) : x = y := by
  apply Fin.ext
  unfold rank at h
  split_ifs at h <;> omega

set_option maxHeartbeats 1200000 in
theorem neighbours (m : ℕ) (i : Fin m) (x y : Fin (2*m)) (h : x ≠ y) :
    PathRanks.Next (rank m i x) (rank m i y) ↔ i = colour m x y := by
  rw [Fin.ext_iff]
  unfold PathRanks.Next rank colour
  dsimp only
  split_ifs <;> omega

theorem cover (m : ℕ) (x y : Fin (2*m)) (h : x ≠ y) :
    ∃ i, PathRanks.Next (rank m i x) (rank m i y) ∧
      ∀ j, PathRanks.Next (rank m j x) (rank m j y) → j = i :=
  ⟨colour m x y, (neighbours m _ x y h).2 rfl, fun j => (neighbours m j x y h).1⟩

/-- Restrict the m Walecki paths of K_(2m) to the given graph. -/
theorem decompose {V : Type} [Fintype V] (G : SimpleGraph V) (m : ℕ)
    (le : Fintype.card V ≤ 2*m) : HasLinearForestDecomposition G m := by
  have he : Fintype.card V ≤ Fintype.card (Fin (2*m)) := by simpa using le
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le he
  exact PathRanks.arrange G e e.injective (rank m) (uniqueRank m)
    (fun _ _ h => cover m _ _ (e.injective.ne h.ne))

end Zigzag

namespace FiniteRankCase

theorem sparseEven {V : Type} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (small : Fintype.card V ≤ 10)
    (hk : 2 ≤ k) (reg : ∀ v, (G.neighborSet v).ncard = 2*k)
    (lo : 4*k ≤ Fintype.card V + 3) : HasLinearForestDecomposition G (k+1) := by
  classical
  have deg (v : V) : G.degree v = 2*k := by
    have h := reg v
    rw [Set.ncard_eq_toFinset_card'] at h
    change (G.neighborFinset v).card = 2*k at h
    rwa [G.card_neighborFinset_eq_degree] at h
  have yes (x y) (h : G.Adj x y) : decide (G.Adj x y) ≠ false := by simp [h]
  have no (x y) (h : G.Adj x y) : decide (Gᶜ.Adj x y) ≠ true :=
    fun e => (of_decide_eq_true e).2 h
  have : k = 2 ∨ k = 3 := by omega
  rcases this with rfl|rfl
  · have : Fintype.card V ≤ 6 ∨ Fintype.card V = 7 ∨ Fintype.card V = 8 ∨
        Fintype.card V = 9 ∨ Fintype.card V = 10 := by omega
    rcases this with h|h|h|h|h
    · exact Zigzag.decompose G 3 h
    · exact PathRanks.checked G G h deg yes RowScan.w7_4_3_0
    · exact PathRanks.checked G G h deg yes RowScan.w8_4_3_0
    · exact PathRanks.checked G G h deg yes RowScan.w9_4_3_0
    · exact PathRanks.checked G G h deg yes RowScan.w10_4_3_0
  · have : Fintype.card V = 9 ∨ Fintype.card V = 10 := by omega
    rcases this with h|h
    · have comp (v : V) : Gᶜ.degree v = 2 := by rw [degree_compl,h,deg]
      exact PathRanks.checked G Gᶜ h comp no RowScan.w9_2_4_1
    · have comp (v : V) : Gᶜ.degree v = 3 := by rw [degree_compl,h,deg]
      exact PathRanks.checked G Gᶜ h comp no RowScan.w10_3_4_1

end FiniteRankCase

open SimpleGraph LinearArboricityConjecture

theorem tenEvenRegular {W : Type} [Fintype W] (G : SimpleGraph W) [DecidableRel G.Adj]
    (k : ℕ) (small : Fintype.card W ≤ 10) (hk : k ≠ 1)
    (reg : ∀ w : W, G.degree w = 2*k) : HasLinearForestDecomposition G (k+1) :=
  if dense : Fintype.card W ≤ 2*(k+1) then
    Zigzag.decompose G (k+1) dense
  else
    letI : Nonempty W := Fintype.card_pos_iff.mp (by omega)
    if hz : k = 0 then
      have none : ∀ u v, ¬G.Adj u v := fun u v hadj =>
        (G.degree_eq_zero_iff_notMem_support u).mp ((reg u).trans (by omega)) ⟨v, hadj⟩
      ⟨fun _ => ⊥, fun _ => ⟨isLinearForest_bot, bot_le⟩,
        fun u v => ⟨fun e => False.elim (none u v e), fun ⟨_, e, _⟩ => False.elim e⟩⟩
    else
      FiniteRankCase.sparseEven G k small (by omega) (fun v =>
        (Set.ncard_eq_toFinset_card' (G.neighborSet v)).trans
          ((G.card_neighborFinset_eq_degree v).trans (reg v))) (by omega)

theorem OMA.solution : OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_R2_H1_R1_H2_R2_H2_R1.H1 := by
  exact fun W _ G _ k small hk reg _ => tenEvenRegular G k small hk reg
