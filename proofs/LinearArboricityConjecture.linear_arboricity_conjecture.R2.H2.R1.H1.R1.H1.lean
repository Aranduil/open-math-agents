import OMAReductions.R_LinearArboricityConjecture_linear_arboricity_conjecture_R2_H2_R1_H1_R1

-- Credit: @yxchen-leo
-- Credit: @yi908478-oss (regular ordering, verification and rank pullback)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/391716
-- Adapted from the Apache-2.0 file at commit 90c855cff48f6b40e93545d7983b0953c61a6cab
-- (blob 40256bab272f5bf26982ef94811a1f6976afde13) via my #392366.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/392366
-- Source: https://doi.org/10.1002/jgt.3190080211
-- Source: https://doi.org/10.1002/net.3230110108
-- Source: https://sas.uwaterloo.ca/~rwoldfor/papers/pairwise/paper.pdf
/-
We treat every spanning subgraph G of an odd-regular graph H of order
at most ten. Restrict the Lucas–Walecki paths for order at most 2(k+1),
including the empty type. In larger orders use the handshaking lemma.
For degrees 1 and 3 sort the rows of H. For 5 and 7 sort its complement.
The ordered matrices cover all cases because maximizing the weighted
adjacency sum forces all inequalities used by the row generator.
The ten order/degree pairs below have newly generated positions.
Every vertex has a distinct position in each colour, and the endpoints of
each required edge are consecutive in exactly one colour. The kernel checks
each hexadecimal hint, the partition into lists and all row completions.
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

namespace RowScan

set_option maxRecDepth 9000 in
set_option maxHeartbeats 12000000 in
theorem odd_4_0 : Solved 4 1 false (complete 1 4 []) := by
  apply validated
    [0x20c20]
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 12000000 in
theorem odd_6_0 : Solved 6 1 false (complete 1 6 []) := by
  apply validated
    [0xe620c20]
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 12000000 in
theorem odd_8_0 : Solved 8 1 false (complete 1 8 []) := by
  apply validated
    [0x524e620c20]
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 12000000 in
theorem odd_10_0 : Solved 10 1 false (complete 1 10 []) := by
  apply validated
    [0x1ac524e620c20]
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 12000000 in
theorem odd_6_1 : Solved 6 2 false (complete 3 6 []) := by
  apply validated
    [0x1046628000000a011023,
     0x30ca1100000008311401]
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 12000000 in
theorem odd_8_1 : Solved 8 2 false (complete 3 8 []) := by
  apply validated
    [0x10708cc5100002206509c06,
     0xe640ca1100002a02411c03,
     0x107208c018400220a331c20,
     0xe4418600880020ce1408c0,
     0x104388a1300001910239401,
     0xa241023380003a0c328041,
     0xe830ca00880028904184e0,
     0x1053880408c003988828c20,
     0xe2320252000041cc220061,
     0xc74146010400410e129840,
     0xe3418450040020c48304e0,
     0xc741460088001a046384a0,
     0x8838cc0104001888809cc0,
     0xe641461008004106711820,
     0x1073144300400320a718440]
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 12000000 in
theorem odd_10_1_0 : Solved 10 2 false (complete 3 6 [515,524,560,448]) := by
  apply validated
    [0x52d2538c203114512486184e0,
     0x59c8a404a3480832a8e240409,
     0x5890a184a72012a404c438c02,
     0x5a8c11a4e510126520a220c01,
     0x12ca1520c4481285046721805,
     0x508c908c870214b494e140c80,
     0x5a14511c613010911d4508c06,
     0x52d2711001299422a46121900,
     0x508c9184870214b488a741020,
     0x3acc14a885100a6510e248101,
     0x10d613912a3008a19928100e1,
     0x3a8465a4810152a40cc538480,
     0x3ac66524412804309d44480a6,
     0x5a8c1424a3009244286611c20,
     0x524a33a0c11006b2094839401]
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 12000000 in
theorem odd_10_1_1 : Solved 10 2 false (complete 3 6 [522,524,560,448]) := by
  apply validated
    [0x52cc908d05101444846541c06,
     0x5a8e44846628122428a139006,
     0x5a14509c8230128128e508c04,
     0x52d27184c5008693090a29c20,
     0x32d050a869200e6428a249001,
     0x299640a06a02467128c809520,
     0x4a14438566180aa390091a022,
     0x1ac485192128064508e548026,
     0x42ce5504c2201282a82701062,
     0x39969289411804a08cc938085,
     0x525643206128147224c228c01,
     0x58cea209060052a41046184a0,
     0x58d471052530064508e50a408,
     0x58cea1052628064128e508128,
     0x5890a09924014c53a8640a120,
     0x5a8c24a0a4080aa3102919c08,
     0x32ca74a882081493050411c03,
     0x424e45a8c1180aa391201a041,
     0x59c6a320450046411d4930500,
     0x22c674a8c2004c75150148c80]
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 12000000 in
theorem odd_10_1_2 : Solved 10 2 false (complete 3 6 [524,524,560,448]) := by
  apply validated
    [0x2ac860a903480625202549c06,
     0x12c2551c80424623914131520,
     0x3a8c35a4a2004c75146122440,
     0x5a14439860104623114139520,
     0x59d4231429200a40994301d28]
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 12000000 in
theorem odd_10_1_3 : Solved 10 2 false (complete 3 6 [518,552,560,448]) := by
  apply validated
    [0x19162520c101d4249823410e0,
     0x52c4909ca620145484c440043,
     0x3ad2650c22280a62054718109,
     0x51d6921841015493890530c20,
     0x31d650a544180a22286138128,
     0x1914259d260814349c8209805,
     0x50889184c801d4b4988140ce0,
     0x5a8e43050518125520c408062,
     0x58946185053812a1a08611401,
     0x20d65508283804a09d24020c5,
     0x20d47589260052352045304e0,
     0x12c285100729883515220a0c0,
     0x32ce550904005491944809cc0,
     0x5a903304e220126428e518041,
     0x31567491411814748d0501041,
     0x3ad2650444280e640d4548801,
     0x31d6552444005424946141cc0,
     0x3a0c25a8a4081451a4860a007,
     0x1a562520c12812a41041380a6,
     0x5a8c44a0e3080aa310e900861]
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 12000000 in
theorem odd_10_1_4 : Solved 10 2 false (complete 3 6 [524,552,560,448]) := by
  apply validated
    [0x5256241823281470a44601065,
     0x4a90512ce4080ca4152120c02,
     0x50969094e40194928cc820820,
     0x20d65509013808a1852610107,
     0x12d013a880314e6428a248460,
     0x5246b40446280ea304a900883,
     0x20d67509060806a111260a007,
     0x5950a310e20812a410e128c02,
     0x3996929142004aa2186909d00]
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 12000000 in
theorem odd_10_1_5 : Solved 10 2 false (complete 3 6 [532,552,560,448]) := by
  apply validated
    [0x1ac493a825300e85192309404,
     0x1ac445142838149208a8004c7,
     0x1a562520c128064128c9080e8,
     0x1904a3ac29301453a4c400462,
     0x32ca8228291810921d4618041,
     0x40d6750826280a43286938041,
     0x3a0cb2a84400466508a748500,
     0x5a8e3324a20046a1112509cc0,
     0x525654184408147224a618402]
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 12000000 in
theorem odd_10_1_6 : Solved 10 2 false (complete 3 6 [536,552,560,448]) := by
  apply validated
    [0x525661a0a20806a4092139406]
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 12000000 in
theorem odd_10_1_7 : Solved 10 2 false (complete 3 6 [548,552,560,448]) := by
  apply validated
    [0x3996851461201444886640407,
     0x20d69508e60806a1112709406,
     0x41c6b51845080ea4192119404,
     0x32d2550904080c53a92418402]
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 12000000 in
theorem odd_10_1_8 : Solved 10 2 false (complete 3 6 [552,552,560,448]) := by
  apply validated
    [0x3a16650ca2081424906141807]
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 12000000 in
theorem odd_10_1_9 : Solved 10 2 false (complete 3 6 [524,560,560,448]) := by
  apply validated
    [0x59148194e1018644890a304e0,
     0x41d6351844081224282721406,
     0x52561320602908a40d27104c0,
     0x59caa41122004a6228670a500,
     0x32ce542882081493110708c02]
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 12000000 in
theorem odd_10_1_10 : Solved 10 2 false (complete 3 6 [552,560,560,448]) := by
  apply validated
    [0x52cc941444005474910618440]
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 12000000 in
theorem odd_10_1_11 : Solved 10 2 false (complete 3 6 [560,560,560,448]) := by
  apply validated
    [0x5a0ca29c6200528518e508c40]
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 12000000 in
theorem odd_10_1_12 : Solved 10 2 false (complete 3 6 [524,784,672,448]) := by
  apply validated
    [0x2acc4520614814940ca708806,
     0x52d250a0e4100c95150020823,
     0x52564418a3081473246500482,
     0x42d47194c01046221c2551920,
     0x3ad06504a301083128e132500,
     0x5906a289070812a40c2611005,
     0x5a923304e2280aa3112718022,
     0x52ce911824014a32204a3a420,
     0x42d472848010d07488ca184a0,
     0x5a923320a20048a28d2111d00,
     0x5a0ea1982401528514e231020,
     0x5a14239824014c521d430a120,
     0x5a541418602148550d09104e0,
     0x2ac8850ce01048530d2a08900,
     0x59cca414600892a408a4184c0,
     0x50d69104e50194940ca720820]
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 12000000 in
theorem odd_10_1_13 : Solved 10 2 false (complete 3 6 [536,784,672,448]) := by
  apply validated
    [0x4ad4809883014a45206938820,
     0x4ad4830c25010835204939820,
     0x20d651290138148488c1180a4,
     0x394c822d43081493940620823,
     0x5a546414610092a1a0c239420,
     0x52566414600894522443404e0]
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 12000000 in
theorem odd_10_1_14 : Solved 10 2 false (complete 3 6 [552,784,672,448]) := by
  apply validated
    [0x2a88648ce10096a49cc309440,
     0x4a96830c250108a1a12239820,
     0x52566408a12006a48828280e6,
     0x5a9262a044004ca3952320440,
     0x398aa5912308126520a020823,
     0x5a54531c81181282a8e400c41]
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 12000000 in
theorem odd_10_1_15 : Solved 10 2 false (complete 3 6 [560,784,672,448]) := by
  apply validated
    [0x42d47218600888519cc250520,
     0x5a90629c6100927428c510c20]
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 12000000 in
theorem odd_10_1_16 : Solved 10 2 false (complete 3 6 [536,800,672,448]) := by
  apply validated
    [0x4ad4830c25201493890309404,
     0x22963488e13006412826480e8,
     0x5a545418820812a320a111003,
     0x5250b388a120147490c518022]
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 12000000 in
theorem odd_10_1_17 : Solved 10 2 false (complete 3 6 [560,800,672,448]) := by
  apply validated
    [0x5a9063948118127428c400c41]
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 12000000 in
theorem odd_10_1_18 : Solved 10 2 false (complete 3 6 [784,800,704,448]) := by
  apply validated
    [0x525681182401543224a8098e0,
     0x52568198412814312428280c7,
     0x5a0ea310a11812851c8600c41,
     0x5948a189013812851c8618022]
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 12000000 in
theorem odd_10_1_19 : Solved 10 2 false (complete 3 6 [800,800,704,448]) := by
  apply validated
    [0x42d4731423009093a8c320820]
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 12000000 in
theorem odd_10_1_20 : Solved 10 2 false (complete 3 6 [896,832,704,448]) := by
  apply validated
    [0x5a14930ca11010951c8309402,
     0x4ad0a310a20814941c4128c04]
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 12000000 in
theorem odd_10_1 : Solved 10 2 false (complete 3 10 []) := by
  refine join (d := 3) (c := 6) (i := 4)
    [[515,524,560,448],
      [522,524,560,448],
      [524,524,560,448],
      [518,552,560,448],
      [524,552,560,448],
      [532,552,560,448],
      [536,552,560,448],
      [548,552,560,448],
      [552,552,560,448],
      [524,560,560,448],
      [552,560,560,448],
      [560,560,560,448],
      [524,784,672,448],
      [536,784,672,448],
      [552,784,672,448],
      [560,784,672,448],
      [536,800,672,448],
      [560,800,672,448],
      [784,800,704,448],
      [800,800,704,448],
      [896,832,704,448]] (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨odd_10_1_0,odd_10_1_1,odd_10_1_2,odd_10_1_3,odd_10_1_4,odd_10_1_5,
    odd_10_1_6,odd_10_1_7,odd_10_1_8,odd_10_1_9,odd_10_1_10,odd_10_1_11,
    odd_10_1_12,odd_10_1_13,odd_10_1_14,odd_10_1_15,odd_10_1_16,odd_10_1_17,
    odd_10_1_18,odd_10_1_19,odd_10_1_20,by simp⟩

set_option maxRecDepth 9000 in
set_option maxHeartbeats 12000000 in
theorem odd_8_2 : Solved 8 3 true (complete 2 8 []) := by
  apply validated
    [0x4148138c40000c309c8500800184e628044,
     0xa08611c05000c309c80114003844329880,
     0x19828388a0000a1110e01980011c0509066,
     0x30d0139402000e2298232000021847004a3]
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 12000000 in
theorem odd_10_2_0 : Solved 10 3 true (complete 4 6 [523,531,540,480]) := by
  apply validated
    [0x2a3a50231003505072186910088480e628443,
     0x28214e650d2011cca48ca1010c348900384a4,
     0x6941cc028824288ea190c9004a3489413a080,
     0x2a424e62086011d0a204a9018e548c82400c1,
     0x89520e61840540cca2a4271012610ca009107,
     0xa150864424c0129240150131ce410469300a8]
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 12000000 in
theorem odd_10_2_1 : Solved 10 3 true (complete 4 6 [526,531,540,480]) := by
  apply validated
    [0x453288038509484a732144180a74a022180c4,
     0x6a3a50510480504a810c86024e32152602022,
     0x14611c640a4a030864494e8004ca1a121010a7,
     0x144394c9404400954932060208273248301448,
     0xa24a026200671288941ca300541114663a120,
     0xa13a149310403292311c012912118045390c8,
     0xa742924088060a864398084948811d2608ca0,
     0x6152507218024106551c2248120114241a0e6,
     0x2a19520389064946400447321211106551900,
     0x2a40d2439802498850090309c495148338500,
     0x141188a641d20124a04048638d211106652005,
     0x242a127118602214648c4101c2a4248538043,
     0xca491030804530483124a838101508c722405]
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 12000000 in
theorem odd_10_2_2 : Solved 10 3 true (complete 4 6 [531,531,540,480]) := by
  apply validated
    [0x26424e21a8a0220490186129cea48820198a4,
     0xe128949310082a92219c24301232988801c22,
     0x6142546390022290648c07104a849c2230c80,
     0x6a424e5010225044629068480a149c4432003,
     0xa908807190c811487324680046a32c2241520,
     0x147310612a5001994929028008282a4c301047]
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 12000000 in
theorem odd_10_2_3 : Solved 10 3 true (complete 4 6 [519,538,540,480]) := by
  apply validated
    [0x49428e530c015146732001488e12152830c40,
     0x6a29921380441152641c612014219cc929001,
     0xe1128692a0c0494432290700523010c728448,
     0x690a90728880508c54112008c49418e129003]
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 12000000 in
theorem odd_10_2_4 : Solved 10 3 true (complete 4 6 [531,538,540,480]) := by
  apply validated
    [0x144118a938500094864a00710c614a90639002,
     0x27518a30090909cca40925181202988311d01,
     0xe1508a6225004844301c8829901310aa48c07,
     0x8a3244119c0550cc720109104e111068494c0,
     0x2a3212321c403052850ce500921100e8310a3,
     0x14219427011284286229827024e408c46424a0,
     0x271a885488c0510c312428014683992011481,
     0x14708864495001254641007184c240d2521c01,
     0x126088aa191005148111d20418a81a441010e6,
     0xa90082730c8809d09309451814440c20324a7,
     0x10609549208e0518641010909c48498e419401,
     0x4941cc518081508a3020e9099211944a31100,
     0x10a10c86005273082919ca82014238cc522401,
     0x4a218a83840928c22524e0218c20a4672a080,
     0x6a32502010254044a31523381211904731408,
     0x14119047424c02192700468288ea48c4620028,
     0x2a4152331c0248c222a1472012101cc51a082,
     0x660a544400a219d093002221541308a448d00,
     0x655212138044408640a4e5301414088532407,
     0x48315200906751d052080908c27220624a8c0,
     0x8938503100a60994522069380484a88608c07]
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 12000000 in
theorem odd_10_2_5 : Solved 10 3 true (complete 4 6 [533,538,540,480]) := by
  apply validated
    [0xa710d49200c1094e432548180884802510cc7,
     0x144104e832405414ca2092009ce511068484c0,
     0x4a224a130d0050c863a120088c820d20104e5,
     0xa74a142200c1321211904501cca0a12520860,
     0x2a298e81880949426020e3208242a86811920,
     0x14638ca12200922828398654806641d2408045,
     0x873054900c452052a11c683008649d03080a2,
     0x24515273206030c4a49c012902921507100c3,
     0x2322546414401154920c2701920304e322045,
     0xe110d48324a008d063a8a01252501883104e8,
     0xa242926200272250251827180a74a06209006,
     0x45328834850050cc42a02049c44399200a0a3,
     0xea48c41320803954448860098234248031447,
     0x4451d203046550823224c5400a90890720066,
     0x492a8e101103404432152a3812011427220c3,
     0x12410ce8504c02a14338041224263a503200a2,
     0x6a31c22410095146720522300873212008865,
     0x4b52126184a01a026490a0389220048539903,
     0x101518443a4a00a909388a30192638022190a8,
     0xa93a901218603a9252044032125004e810c86,
     0x69520c2390013282848ca2381270804520cc8,
     0x26190ea488a02a5020986021d443950148803,
     0x690a146288e0184e62a88900889400e3098a2,
     0xe950446290081a8a6485041012619c80404a2]
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 12000000 in
theorem odd_10_2_6 : Solved 10 3 true (complete 4 6 [534,538,540,480]) := by
  apply validated
    [0x811290648ca04804309d06290a13886452406,
     0xe152446194082044a31d2340049320e009065,
     0xc15104829c0930861215283814808866200a9,
     0x68524e2298200946951d02010e41a441300a8,
     0x14439862484083254409c60414c120869414e0,
     0x1434040531c890a0833a846024c21848549d00,
     0x69328a201c282282249865400c849062080e5,
     0x2628c8a121203054810c85024e220d2601501,
     0x6748102214c1410415180748c2849cc522860,
     0x274292520cc011d4931461020a91200438cc1,
     0x1472a08208c09199092808209c442a54141860,
     0x241a8a849c0240462224e62814640824024a3]
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 12000000 in
theorem odd_10_2_7 : Solved 10 3 true (complete 4 6 [537,538,540,480]) := by
  apply validated
    [0x148214e208c090a8c92888041cc848c41290e0,
     0x14208c853a4c018548310a90088939900188a1,
     0x67329220948009c68328a0489212988341c02,
     0x1412910939840408811a8c049c894040619447,
     0x27315424910051c864044900c2928c8701848,
     0xca0a125180e2518e8184492806148106214e2,
     0x444a8a13a0033a92508c4430024394c910068]
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 12000000 in
theorem odd_10_2_8 : Solved 10 3 true (complete 4 6 [538,538,540,480]) := by
  apply validated
    [0x166384891a140410411a4e0314e14886429808,
     0x1462206112407090c552447180673250400445,
     0x10a2988208127510654052238067494c201028]
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 12000000 in
theorem odd_10_2_9 : Solved 10 3 true (complete 4 6 [531,540,540,480]) := by
  apply validated
    [0xa251c244012311cc42a923004a30892831c80,
     0xe3514483040928d074802611147418a408d20,
     0x275112028c46119092902038cc208c8951500,
     0x10112865490e0094e4189203214119008314e9,
     0x454a88309d00094861a1270094221cc042423,
     0x1611a487328022a4014184321c25218e812460,
     0x14628c29008e848c2221d0a300e928c80104c8,
     0x2a21ca04086929d2808c403114209066494e0]
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 12000000 in
theorem odd_10_2_10 : Solved 10 3 true (complete 4 6 [538,540,540,480]) := by
  apply validated
    [0x283a8c520809095462090748120298e240c24,
     0x4a4950708c0618549410c51012339040094c8,
     0x614a90429802494c3205023806a3a42500888]
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 12000000 in
theorem odd_10_2_11 : Solved 10 3 true (complete 4 6 [540,540,540,480]) := by
  apply validated
    []
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 12000000 in
theorem odd_10_2_12 : Solved 10 3 true (complete 4 6 [519,774,664,480]) := by
  apply validated
    [0x147208c12a0093a822190c8480c340927080a4]
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 12000000 in
theorem odd_10_2_13 : Solved 10 3 true (complete 4 6 [533,774,664,480]) := by
  apply validated
    [0x82428c748c200954419c48024e51888848026,
     0x103514c748041494e430462020613154748880,
     0xca12503090a03048341d20114a850d2121807,
     0x8831d6a1840549c6011028314a148c4641c80,
     0x103518a938440320414a86501d21280c338904,
     0x120284c720c4830549414e3008860a8e249460,
     0x144104083a4c53a42a2984440066404e911404,
     0x124114c009d030986a289203a02a314e812480,
     0x1032a84149c04520673104148049314e102083,
     0x692a906204023290320405124c8188850a4e0,
     0xa80a542218e01994808920215241046731408,
     0x14540c47484803052a11c802a0444950730403,
     0x10651441200e9504c33952820106190a911c01,
     0xa150c07220c909c854a86830103310a70a402,
     0x142314874a001498253a868200613a4c540044,
     0xc14a8833940852047184a03244549cc141060,
     0xea088a4419204846511c80320281a54229807,
     0x24518a910d0008d28514e011923090e8018a2,
     0x8a3040742443098854240238d0119449228e0,
     0x2a2912730860095444a047019213906828046,
     0xe248c8a3002828927191013014510c2742406,
     0xc2491482846009509208e01982a1a50729802,
     0x141418e91904020941320032a4891050719805,
     0x81489453806830509190e51014538c8810409,
     0xc250d05200292090a49ca30042920d0729840,
     0x6a29d04100290990938d422812619c0111504,
     0x27194c22250021d46484430202720d4901845,
     0xe510469020c41288931c2040d4241069384c0,
     0x27514c9189003a885185003252228ce820406,
     0x1482082519920124ea41461018444a001314e3,
     0x232914732402510e241925080c34844501c88,
     0x14131d041a405404ca21ca2480874990028443,
     0xe451522300232a822198e4480e40a46011506,
     0x1412904819c09404ca29c64480a71a12021822,
     0x2651c8919440091063892028cea2152130803,
     0xc91a90220025404a3228e910029214e232003,
     0x10a204a311c095202419847480274a0c2010a3,
     0xc24046a394093892a2a0813012700825190c8]
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 12000000 in
theorem odd_10_2_14 : Solved 10 3 true (complete 4 6 [534,774,664,480]) := by
  apply validated
    [0x291a88511c08228c209c0848cc80892519c80,
     0xca1a122080a44094129927181061046901487,
     0x1460a0e248c803914308126414e12146848046,
     0x4a290e808123508e3414c148046220e348405,
     0xca190413a4052054811925181223840821466,
     0x67514c248024304624a0a7011413910618920,
     0x141288e61a5000a8e628d09008453a4c118088,
     0x2a41d243086051c462052040c264906241c05,
     0x4a3950118126095263a904180814a00638ca2,
     0x1030888a2a4e0128862a02049ca33a40640824]
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 12000000 in
theorem odd_10_2_15 : Solved 10 3 true (complete 4 6 [537,774,664,480]) := by
  apply validated
    [0xc15244419ca02244708068315414086929807,
     0xaa0a126110603848351522018a248d0730081,
     0x1250182810ce40910951c451802a30d2828807,
     0x126114830a90052046090072a4a14240620c47,
     0x14539881488081a42638805410615152740880,
     0x81508e940cc01112a29c201a0c908c4702085,
     0x4a324e32050050d0511c24024a33a12130082,
     0xe15904a49860394434810430469320e228404,
     0x1065044449c053952a2206130120384c4188a8,
     0x4a2a0860246151885385091004622121180e5,
     0x86104ea480a3128c9414e1200664810411427,
     0x890894530d0022408384c2194c12286828122,
     0x14719101114092050a49ca3100c349007088a8,
     0x124308603850528d2a404c410102504c929007,
     0x49300e320505220c7504a918148198e4080a9]
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 12000000 in
theorem odd_10_2_16 : Solved 10 3 true (complete 4 6 [540,774,664,480]) := by
  apply validated
    [0x14228c8931c013246400828394880a8e619520,
     0x274a904298402240710465418683254228027,
     0xa33894930081490e2198050a0a14a90439860,
     0x14309889020e23a403204a64082641d2a11460,
     0xc15244428d00124a0310e8184282a542200e6,
     0x265152240ce05144740469018482912009c66,
     0x690a906010a2128883942648028298821a407,
     0x8a30828380692092652003094c3088872a120,
     0x101188ca29c092a901498e3201262040341c45,
     0x146204e34240249023128e5400c44240238465,
     0x283254428c07095281804621c2a41527188c0,
     0x2a29d2310104504c838ca2024a11892441cc0,
     0x2a28d0638049408c41a4e1014274a145190c0,
     0x10a2144700526094ea30d0448103288263a404,
     0x25424e2190060a86941880289433848649440]
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 12000000 in
theorem odd_10_2_17 : Solved 10 3 true (complete 4 6 [549,774,664,480]) := by
  apply validated
    [0x6652422400853942a20866480c24052039065,
     0x4a41d250048351461409260108649c43404a0,
     0xaa3a40808864090e61a4022a0a1428e648880,
     0x26520a9208600a0c92894401d243980140ca2,
     0x14121509188c00a8c919c40214a74850200cc4,
     0x89128c11a0e0091091894601ca34850039844]
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 12000000 in
theorem odd_10_2_18 : Solved 10 3 true (complete 4 6 [550,774,664,480]) := by
  apply validated
    [0x2349145418405204329889004e24806831481,
     0x4829944005270994518888024251a488118e0]
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 12000000 in
theorem odd_10_2_19 : Solved 10 3 true (complete 4 6 [561,774,664,480]) := by
  apply validated
    [0x660a4e2428a01248a300613a0c919041020a7,
     0x6a3050500924504a610c8848102284c938c04,
     0x125104c3380882894339921201041282649c03,
     0x264a88341ca0288e14192020c6a3852511006,
     0x14241c6928081394241246830103504a648807,
     0x14122045498e0208e1415201990a2902232407,
     0x2a3a0861a4a029d2251020320e24846441805,
     0x14408d09118a02a14148c8601c6931c2502082,
     0x104314293a860228c80804919526204a302047,
     0xe24a82440cc028ce2519200912021c6232025,
     0x2351889288e051c4119520310483240129067,
     0x674a905100c1099451a504100e51852811804,
     0xc452062480a13a424100c32a0a30894639120,
     0x23514e9018825202720c49280493990328024,
     0x8a09843395205204538c20224674a0a011881,
     0x493a9053102042825180c72250120cc748805,
     0x2430ce8480450a86449845401434180928881,
     0x2a3950331120289493980320502284663a404,
     0xe25242628d002a468008c709081428e648c02,
     0x14541c23498043a8244a066280c81a482080e5,
     0x101228c3480e54902501c4830c24524623a0a0,
     0x121188c4520055046541c86480251a48039902,
     0x10a10487015263242a408e5181271146009888,
     0xea20c2640809498672848040823328e548880]
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 12000000 in
theorem odd_10_2_20 : Solved 10 3 true (complete 4 6 [564,774,664,480]) := by
  apply validated
    [0x612a8c449c0252062394c9080893200128867,
     0x1460a04301489090c351c49014464a0a3204e0,
     0x145104e81912009125428e018867484c411408,
     0x1013154722440199272848012147114201a089,
     0x14229869020e10a8e4320a2480261950911c04,
     0x4621d23404052894909c801a02a30ce82a440,
     0xa352447081043a825188c848025410e249803,
     0x1450890749860419451248009cc41246009ca8,
     0x48224c3280e128c28128e44802a3a0a410c09,
     0x27298645244051ca11a4880188748900194c1,
     0x1430a045490e03a8a309808488c410d28080e5,
     0x101228a74804351ca808c82024e1214434a0c0,
     0x6a3a0262880941025524e3300653a4c040482,
     0xc350889094e0510e8304021a4a11a4e620102,
     0x1060914919ca02a4ea404c301120188e429901,
     0xe149148188c00a4a640c803882752083014c9,
     0xca4242720c0550ca1220c910047480a409868,
     0x65520c148880494430a90701123388a601028,
     0x127184c5220020912a418471804821d4330029,
     0x10610469514e051902280640a448224c518407,
     0x12410468514e0111483012119520384a619048,
     0x814894741860391211a006288ea2902242406,
     0x8649d43404a030d48204a2024e910ca101888,
     0x10a20c2602447120a74906009941310e92a040,
     0x6a2a4271010609128508e3280870a4c010ca8,
     0x234988a4080549426120e32010a20cc138049]
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 12000000 in
theorem odd_10_2_21 : Solved 10 3 true (complete 4 6 [568,774,664,480]) := by
  apply validated
    [0x27495025100609d4928c82301261140141c83,
     0x1411a04429d201a8e609049020c34900141c45,
     0x148088e620d2029d411a486020c91a04520027,
     0x274a90510c061a8a1399024806609d2401502,
     0x124004c7408651110a300e30a42519882524e0,
     0x12400c28314e2204c7524a8180281a8e430122,
     0x244a146100e30a08a38869301272182300905,
     0x147220a208123419440a44701427190c911500,
     0x672982a1240418525520e41012301888088e5]
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 12000000 in
theorem odd_10_2_22 : Solved 10 3 true (complete 4 6 [519,788,664,480]) := by
  apply validated
    [0x145198e9400412852851c86100a23a42040c86,
     0x14338901494803a82219406424660a4a441c02,
     0x4a3a4c140c802846a4a0c011125004c238d04,
     0xe452466404a01248629c011a14240cc538409]
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 12000000 in
theorem odd_10_2_23 : Solved 10 3 true (complete 4 6 [523,788,664,480]) := by
  apply validated
    [0x251a9270188238462218aa480890190709462,
     0x14341481498e04054228c87024a2424e600483,
     0x141215074880308d4629d0048846414e149060,
     0xaa3a50301022110c75242028d040986711520,
     0x272988350920504c4024e3120a11a0e930082,
     0xc90a14329c0208cea424c51012500448198e4,
     0x472150901861288e3510c90808a418e208c09,
     0x274a8c41804832903104a448045410e349801,
     0xe5524620900632881488e028d051106909cc0,
     0x1012a88930c07205423a0a34812510c8039901]
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 12000000 in
theorem odd_10_2_24 : Solved 10 3 true (complete 4 6 [526,788,664,480]) := by
  apply validated
    [0x148290c31040949c462a888080a33a44130088,
     0x2929947220603888a4a0c008ca91a04009887,
     0xc14a144180a7118883a461014a851c6410520,
     0xc80912301c4530548494641002a4246411807,
     0x14138c44424a032443080a83904621d41480a3,
     0x141308644a0050992a288874008909c0611468,
     0x14338500324a422041494c7181015086439409,
     0x292286629d002290208cc02a4a70890921803,
     0x1464140110d243892a098801a06129cc820920,
     0x141190e8498401a8a849c01110444152138c06,
     0x10a090a3018e9498403a085184674a141110c0,
     0x141218a81a402205423150048ca90890331c80,
     0x14141cc520d202894749803090e228c2932004,
     0xc450d02095200a888188a602426190a9020e2,
     0x14541c81101262a069080863882a28c82424e0]
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 12000000 in
theorem odd_10_2_25 : Solved 10 3 true (complete 4 6 [531,788,664,480]) := by
  apply validated
    [0x615212539002504c2224a03a0a90890730c80,
     0xc30a04a49ca03888a4a0c01852410c07094c8,
     0x14818446024a40986752448280c342445080e4,
     0x2929062329005188718048484e11a40541882,
     0x147090492a0c03282848c07290a30890732404,
     0x14129d03324022052a41c603146809d2429840,
     0x14508868018e948c24118aa400874804328506,
     0x4939904094605a0272a844024e54882019888,
     0xa71046a480c43052311c8540089128c71a001,
     0xea1a4800984508d0731524008c90914728d00,
     0x81309491a005488a409cc3400a242924018e1,
     0x1461888809c094194508924380472a50100c86,
     0xca20c413a4a0510e5400221a4483112128c07,
     0x141208e61a4053050a49462380c90050328887,
     0xaa41c6121809111453052718124300a208ce8]
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 12000000 in
theorem odd_10_2_26 : Solved 10 3 true (complete 4 6 [534,788,664,480]) := by
  apply validated
    [0x2a198a83a440224ea4046501922290e830023,
     0x2852464118e04808219ca6404860a8e349402,
     0xa1428e41980911d4629128080c81912128047,
     0x103508a709809519033840549101314833a440,
     0x147099031248009d4520808498e91904128106,
     0x10a10cc501c2930548114e4025261948111d00,
     0x2a41cc418920288e9190c1021461142820127,
     0x123090aa41840518230208549ca910d0709804,
     0x264a144100a7508e41a501300490208539861,
     0xc80a92311ca01a8c5408014912611c6440025,
     0x86105491a0a049c40090a61a0475190328409,
     0xea284881a4c0504a311c89018a74a00320446]
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 12000000 in
theorem odd_10_2_27 : Solved 10 3 true (complete 4 6 [538,788,664,480]) := by
  apply validated
    [0x69284073090450502390c548126188e851401,
     0xc220d47484a050cc8104a022469394c111008,
     0x147088a448c0841942090072a4e2204662a500,
     0x2a19487419203852a28cc0408454188348407,
     0x142310e8005251a0c7484442806151d0449802,
     0x14728c4908106224e2400a130ca74a04151880,
     0xa1488645190038d4548024118890810619ca2,
     0x14120c46424a032049090603944a320830a407,
     0x6a0a0c4124a031023121270154820ce608122,
     0x14331d01289203a46a21820120a149c4321808,
     0xe25052430068504a638c82480c91010721461,
     0xc120c492a9002a46710028218e250ca801829,
     0xe150d26414022a4e850464301203886530488]
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 12000000 in
theorem odd_10_2_28 : Solved 10 3 true (complete 4 6 [540,788,664,480]) := by
  apply validated
    [0xaa41c23010c9508c8190a00a445418e119120,
     0x14118885499004094521c0149887124c009503,
     0x291a146200e21152a404e62004901cc419428]
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 12000000 in
theorem odd_10_2_29 : Solved 10 3 true (complete 4 6 [547,788,664,480]) := by
  apply validated
    [0x14238cc92840808ce8214c91006a384a011109,
     0x2a3a0851240608cea224a03092228cc821c20,
     0xe12a403320825184342487004235112541c40,
     0xea2a4482040651107284c34804548107184c4]
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 12000000 in
theorem odd_10_2_30 : Solved 10 3 true (complete 4 6 [550,788,664,480]) := by
  apply validated
    [0x1412910349cc041943284403a4a3408e649001,
     0x14708ca4021221a1474844501101190c929c40,
     0x2a3a064308093050448ca011d45110c93a020,
     0x1440944801d2620926094e040ce50892a41880,
     0x14708cc92a0020a8a71a0c2480453990918024,
     0x251a889380c228921399032008a088c819c09,
     0xaa0a066110091a0c53848910143410c500449,
     0x272a869100865048511cc8024a2404e648c80,
     0xe929143080c83102a41d2518120384c440ca2,
     0x141188c54240439522204604188a304e32a500,
     0xea291233040850ca700509110a23850448cc0]
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 12000000 in
theorem odd_10_2_31 : Solved 10 3 true (complete 4 6 [554,788,664,480]) := by
  apply validated
    [0x1434048638920098851892041d0150cc439409,
     0xa852461010c730c2821ca9101461a04121409,
     0x28510e530c09128c938ca12002620d0901ca2,
     0x8809c461a4a03282449c03114e1524a419802,
     0x2920d4628900514e308920410a81242401cc3,
     0x4a39100324251a42851c86008c14a08519c40,
     0xa348947005044102a324e5180292150718046,
     0x234a14629c40510c80a443014271990910085,
     0x482a881300e912405418e408ca30892a31100,
     0x293a14428c06428261900911cc14910538c40,
     0x493a8c1290080914619d25100693980111105,
     0xe9228261a005184e8314891006a2852041cc2,
     0x61515064804450c2411925380a90806439848,
     0x82480c5404e350c24119090150a088c339120,
     0x61524a838044129064902301d21288e830c80,
     0x148198412240719825391091004a31c800a123,
     0x87128c50a4033114148905180672992010488,
     0x282992a19c0409867220492804a32003204a9,
     0xe40a8a61240340c22518a93806648500214e2,
     0x66404e24a8a01a8a938408208864242019447,
     0xaa3a46201026484c32a0e2010c14244a290e0]
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 12000000 in
theorem odd_10_2_32 : Solved 10 3 true (complete 4 6 [556,788,664,480]) := by
  apply validated
    [0x650a8e9120041190748d4508124008a63a061,
     0x8a40522194e021c490142640d4220ce602121,
     0xe41282602123091493a0432812238c2530104,
     0x281a4ea21840514e140d24008464240120ca7,
     0x8641c2248ca050cc12812838904504a730c09,
     0x10351026381225202539849200890880539903]
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 12000000 in
theorem odd_10_2_33 : Solved 10 3 true (complete 4 6 [562,788,664,480]) := by
  apply validated
    [0x272206a488c01288648500195243980141443,
     0x101510c749440390451a920098e9188050a0c4,
     0x1013114938c0549c2011468218271990a2a440,
     0x2831d4228d200a14548c8601ce9100a432061,
     0x472914148cc052044098a7024472190918025,
     0x8a119280806721c480952600ce1524a332040,
     0x65399424840449ca120c48300aa3852330088,
     0xcb0a0454900a218413a465400e54904100cc8,
     0x8a408c008ca9488811a14728124080c711468,
     0x6a285273088011145484c800d260808341ca2,
     0x81524e32804850466120a9200291a0c521c02,
     0xa8128e4080691954909d040090609443490e0,
     0x823290048ca1510253a446400c1190483a405]
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 12000000 in
theorem odd_10_2_34 : Solved 10 3 true (complete 4 6 [564,788,664,480]) := by
  apply validated
    [0xe14a86540806309014954438122018642a0e1,
     0x2851d2511006208e90150130d44088e642460,
     0x272990a124804288231c2048d27200a21a026]
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 12000000 in
theorem odd_10_2_35 : Solved 10 3 true (complete 4 6 [568,788,664,480]) := by
  apply validated
    [0xea0a44628c0850cc720522400e51a420120c4,
     0x275192321402519040892029ca71050449860,
     0x2a21527188c0385434a0c400921380a320906]
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 12000000 in
theorem odd_10_2_36 : Solved 10 3 true (complete 4 6 [519,792,664,480]) := by
  apply validated
    [0xc40886a494e032849220a009d23300e809444,
     0x245152810ce0480c50904838ca30a54640082]
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 12000000 in
theorem odd_10_2_37 : Solved 10 3 true (complete 4 6 [534,792,664,480]) := by
  apply validated
    [0x4622901480a3304821a0e548046524a401c28,
     0xe150926414805142219d00324a71850901882,
     0x2a1a4c728808520a220027324e408866424a0,
     0x443152141c03514e130d2440023518e828049,
     0x6131ca4524405190209067024a14880721903,
     0xaa404432192049ca40a866021211804539904,
     0x6a0a124394022094149ca330127080a418906,
     0xc15244541c80384a21a920218e9200a230d01]
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 12000000 in
theorem odd_10_2_38 : Solved 10 3 true (complete 4 6 [540,792,664,480]) := by
  apply validated
    [0x1012a8c33900921c2231528180255106740126]
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 12000000 in
theorem odd_10_2_39 : Solved 10 3 true (complete 4 6 [550,792,664,480]) := by
  apply validated
    [0x148088e329009428a120c47480283246011c85,
     0x8232909004a3508a122126180492990138c04,
     0x142404c520d2049c222a880320493910518406,
     0x2a419222900749c6601424120c45244139460,
     0x146104a848ce00a8a718909010a71202901066,
     0xc80ac8a180e5484a610ce8200454192309007]
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 12000000 in
theorem odd_10_2_40 : Solved 10 3 true (complete 4 6 [564,792,664,480]) := by
  apply validated
    [0xe151048300a949c85104034182a324e3408a0,
     0x101189463a48019520408e62046a09928280e2,
     0x2550d27400c4414462240138c2a20ce8124a0]
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 12000000 in
theorem odd_10_2_41 : Solved 10 3 true (complete 4 6 [568,792,664,480]) := by
  apply validated
    []
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 12000000 in
theorem odd_10_2_42 : Solved 10 3 true (complete 4 6 [771,780,720,480]) := by
  apply validated
    [0x12708883518082a828119232012501cc112083,
     0x148114262012329c4940cc4080a7524640a006,
     0x1022914919c20090c83a443014aa11d2302024,
     0x145389030a4c0119090046521c2921d0351802,
     0xc14a843280e82a8e2410230242432127188a0,
     0x14508883418092a827110c8480c34802821ca2,
     0x261914929c0230944094e84812229cc402061,
     0x232a886125002054940cc028920118853a023,
     0x1413950649040128a740c09090482992038483,
     0x1022a88919c20510413200548c8909d0229803,
     0x12130c44520a01a825380c84882541d2221803,
     0xe34a8a8018222846811cc9011444082619520,
     0x82428e9198203112111c0540c2a1912731402,
     0x2650d0401ca9385255208618047214c940061,
     0xa74890a09880510c11250028ce92900340446,
     0x1460910329c0929d2a40444300a93840620868,
     0xa15a0e44880a224201190538d013104548ce0,
     0xea089261900851c82015014990608c4449ca0,
     0x2a3990428d200a14439443024612a504008c7,
     0x1460910228d203052a4148201cc34844029d04,
     0x2a19ca24a00452066384a92010618881480a7]
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 12000000 in
theorem odd_10_2_43 : Solved 10 3 true (complete 4 6 [778,780,720,480]) := by
  apply validated
    [0x4751523404060a865490e610121214c740043,
     0x27510c312120514e810c29018c820865480e1,
     0x10a08865399202182a10ce901527008c12a083,
     0xe552441200c85146821c29100c22250538403,
     0x4441d21194065046831ca9200c822923080e5,
     0x2648d48288045090609403224e1190a642440,
     0x23424ea31440309444242500c2722502018a3,
     0xe51844a480c4391491a0c5080493008540ce1,
     0x27228c512460205064940311c265250321c05,
     0x1443a0612a4063244408ce041501514c718920,
     0x10a08c44398091a02a288e9300a34a04101887,
     0x141314eb490604848730c402a0a34804139888,
     0xc80a8833a4a049ca320801320ca20d2509c02,
     0x14129d04180493282810ca70248808923398a0,
     0x4a201013a4c5184a732448200a141c4951006,
     0x4451809185073048311d492812138cc428808,
     0xa11a5443200238d4548048099223986520500,
     0x14431d020a4600990a1a44501d011984901487,
     0x6a39924008253046a490a8100261a08929c02,
     0x2a28ce44012248cc52050201ca13a904124c0,
     0x14810ca131120094ea48880198c30a04929007,
     0x10a194c43a4202090a394201a52720cc1008a8,
     0x10512881300e92a9070904602522218a740460,
     0x27228a932060091463a402194c910505200e3,
     0xca1052441ca050467221260088132505008e3,
     0x1222142a3a0033954148c803082931065120e0,
     0x14120c0641ca949c611110a300674942401848,
     0x10a30c24024e5418412a4ea2012708c40290c8,
     0x2a4112530c40204c74946012143098a822402,
     0x14509c82199202094649c6009449298e300488,
     0x245250238cc05046829c09110472a4c408068,
     0x141310a3488e03a441510a041889100c3414e1,
     0x86504493806549c220148830cca091253a040,
     0xc15a5031140a0a4c44144338045424e301824,
     0xa14244a310e04944019cc440501514c919007,
     0x6a094c24a0043854448cc24012331c800a045]
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 12000000 in
theorem odd_10_2_44 : Solved 10 3 true (complete 4 6 [780,780,720,480]) := by
  apply validated
    [0x4751109018a11a82531128100e120ca941802,
     0x14728c40405240950a31c44480a141d2619002,
     0x14409d062a460228460a0091944821523080c7,
     0xe910543220c051ca11012322047224a130103,
     0x2a418a22012708cca3944448124004a239903,
     0x101228a93986039549204403212709060320a2]
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 12000000 in
theorem odd_10_2_45 : Solved 10 3 true (complete 4 6 [774,792,720,480]) := by
  apply validated
    [0x233954920806514e822461300e91002530c88,
     0xe24a8a608c08228c1489051812329cc040482,
     0xaa40524118e009c6a2a4c80092608864400a7,
     0x14241c2500c892054638ca9008c92046241ca0,
     0x8a404462a4603246250500214c11a48541c02,
     0x142214660a009228c140c45480251a50701844,
     0xe150c462212030889020e30942a31ca448c08,
     0x29399432804851ca118928200813a50311805,
     0x48510062a4272a822190c8480c30a04921407,
     0x47228c14a0034888629c28180e40892a30103,
     0x14620d0200525395414a086180e30948930048,
     0x14138cc51250042825198e049047214c14a003,
     0x142298293910028c29520c4008444810729861,
     0x4551d204102349427321422012510c0732024,
     0xea094684804608ca9428e20112431ca140860,
     0x145404e2324604154221c2049827190a9020c2,
     0x14518407325022a443090ca40086124e040465,
     0x1413984428d20228264146048861394c900904,
     0xa350506011222a82248c88301251002720cc8,
     0x146204683a4a03092821c0128cca2212138c05]
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 12000000 in
theorem odd_10_2_46 : Solved 10 3 true (complete 4 6 [780,792,720,480]) := by
  apply validated
    [0x144088a9320033a88208128314264112311ca0,
     0x145408c3011213a464100262a0e50a92830880,
     0x2851125388603046941ca40094141c6520126,
     0x6a09507480445146220509300874840519848,
     0x890890551c033242400ce22a14808c85324e0,
     0x1453a023201263a44419408098e4504a642460,
     0x291948650900504861250039469080e621448,
     0x483152401c232050a394c302461520e511920,
     0x1251006731028218295206228047524c128c08,
     0x144398490810319c2532502200c15112338805]
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 12000000 in
theorem odd_10_2_47 : Solved 10 3 true (complete 4 6 [788,792,720,480]) := by
  apply validated
    [0x2a40cc510124099033a8a910122214c838403,
     0xc40a9281940751c822a42040c81398491a0a0,
     0x2550cc8124803a440190a8305470886931008,
     0x234a8a63a04021c294154301927208a041823,
     0x4a200c74a02549c25128880182541cc312480,
     0x126088ea41460184ca2a007124e9010a219828]
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 12000000 in
theorem odd_10_2_48 : Solved 10 3 true (complete 4 6 [792,792,720,480]) := by
  apply validated
    [0xca2202201527288e94102030d44088a848ce0]
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 12000000 in
theorem odd_10_2_49 : Solved 10 3 true (complete 4 6 [774,808,720,480]) := by
  apply validated
    [0x4a214c1020e9094674a0c400887484ca28d00,
     0xe22292830c011a827499041012231c0519028,
     0x8752441300683902a499030082819524308e0,
     0x10a284470106950c272a08910028290e612403,
     0x251a92241c80518881012509c28214e648803,
     0x148110e6480232052838cc50082a418672a440,
     0x612a909118801288730509014a241c2901066,
     0x1460890329d203902918906014ca0906740125,
     0x148090663a44021d4931461020e91100328506,
     0xc4505001152309c6440949300e908c85400c2,
     0xaa12121390c0418640a4e2014c22290900465,
     0x126008e3215010a464299424008a1190328029,
     0xa23a428510062a141110e930123080a641c44,
     0xa24282921c0649c8500828199270948a30d00,
     0x10a188c12a4e031028480a219d4309c8941402,
     0x144120a1300691a4c50910201ce11a545408c0,
     0xea18828298092090a300670a428194e432440,
     0x6151cc82a4400a88332120288e22a46640404,
     0x14140c8601d2209923390402a02a190e2424c0,
     0x10608d422a4e040c262a4e2011453a08208069]
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 12000000 in
theorem odd_10_2_50 : Solved 10 3 true (complete 4 6 [780,808,720,480]) := by
  apply validated
    [0x14808ca031c493a441299444008911d0628c01,
     0x614a8c828044504e3110a9400e9184a641002,
     0xe510c8148106520c40804928d060a869388a0,
     0x23428c728809110c74046928148284e019049,
     0x890894541c603050a2246701523014c740824,
     0xc1490453a003504653a0092082a314871a440,
     0x88104e35192042823214c7024653852021848,
     0x148284e21a4803a4452010130c612992452002,
     0x2541c8910c06090c9520653802a3208218125,
     0x1450a087188090a06a288e0490a14a0e3208c0]
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 12000000 in
theorem odd_10_2_51 : Solved 10 3 true (complete 4 6 [788,808,720,480]) := by
  apply validated
    [0x281a8c538920488a60a0e020c2a3948812406,
     0x692854612080504643a0062a4a11a50639002,
     0x2a3148340920091261a8480152231008184a7,
     0x14121909388052850951c64300443a4a019901,
     0x48510c10246750c2531c89100c91910238405,
     0x1412a046490e00994818885024e1190a902046,
     0x89384051984852064088a7481050a8c321c09,
     0x1413104941c052a44138c0622023520e611120,
     0x233288848805508c8214203a5012906749840,
     0x10a194c148087520a309809391012144730d20]
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 12000000 in
theorem odd_10_2_52 : Solved 10 3 true (complete 4 6 [792,808,720,480]) := by
  apply validated
    [0xa850c413900940c2a29cc0124a241c2920cc0]
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 12000000 in
theorem odd_10_2_53 : Solved 10 3 true (complete 4 6 [804,808,720,480]) := by
  apply validated
    [0x8a09d28194c049ca011066404c4089471a405,
     0xe4088aa324603952118806411023288709409,
     0x28514e43246021c22480c51a06a4182220127,
     0x145404c7110093a8a408d28300c2480872a061,
     0x815190928c072202230d2728148194e008889,
     0xa7505023248012907204c048d27280441a026]
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 12000000 in
theorem odd_10_2_54 : Solved 10 3 true (complete 4 6 [808,808,720,480]) := by
  apply validated
    [0x14409900188e919d2500444418880892351ca0]
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 12000000 in
theorem odd_10_2_55 : Solved 10 3 true (complete 4 6 [780,816,720,480]) := by
  apply validated
    [0x8a398231010938469514460210309885488e0,
     0x147094c91208041942200a9384e920c22300a8,
     0x254a8c7209000a865418490112601068104a7,
     0x14719025499003288209d20194271a4c520808,
     0x82399490806550503118a938069284e222006,
     0x26510624240550c2622049280e11912530048,
     0x6132924408a032023490a0389441050619c09]
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 12000000 in
theorem odd_10_2_56 : Solved 10 3 true (complete 4 6 [792,816,720,480]) := by
  apply validated
    [0x10150ca73240430483128e92812538c0131048]
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 12000000 in
theorem odd_10_2_57 : Solved 10 3 true (complete 4 6 [808,816,720,480]) := by
  apply validated
    [0x10610549194071a825418e2480e54888030503]
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 12000000 in
theorem odd_10_2_58 : Solved 10 3 true (complete 4 6 [816,816,720,480]) := by
  apply validated
    []
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 12000000 in
theorem odd_10_2_59 : Solved 10 3 true (complete 4 6 [900,840,720,480]) := by
  apply validated
    [0xe12286612009124e5518800a02939483120c0,
     0x124308aa1a0014846539902200a71a922004c4,
     0x147094622212021d21408c301523094ca40044,
     0x1025148718029228e1320430250430462494e0,
     0x28228c549c60094e332920110693040221507,
     0x144404a21a4e011127428c008cc24808538c28,
     0x475148908c0630d014940411d424146409d20,
     0xa13a54620c0811d44400c9284612a0c748880,
     0x8a09d2830c40305241a0e028901228a710c09,
     0x1422190900c270a90449462380c412121280e3,
     0x26510a80244348886020e128c25428e930880,
     0xa7509210106651047284c34810620829380a3,
     0x12130c44515000a8a720920419243004708ca8,
     0x14338488298091152700cc1220a13a50a208c0,
     0x14328489118e0184e92a08011865520e100924,
     0x10a30c82005273204a0952718126090e240065,
     0x1424142919c80184a951d020102919c8601448,
     0xaa408e122406305032244538066520a2080e9,
     0xc4508291a0a0428c128867024243a4a010cc8]
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 12000000 in
theorem odd_10_2_60 : Solved 10 3 true (complete 4 6 [904,840,720,480]) := by
  apply validated
    [0x144098e848860284e351920208c30a04921c05,
     0x65428e9080442a0614a8e4008474948119900,
     0x88329230940732868090a93812221ca608068,
     0x2a219234004508cc8480853894511c2849880]
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 12000000 in
theorem odd_10_2_61 : Solved 10 3 true (complete 4 6 [904,848,720,480]) := by
  apply validated
    [0x28228e2324030990448c403942a4148349cc0,
     0x2919d46209003a8a312020325271944141804,
     0x28328a311c0949803120a43842a29d28208c0,
     0x14808cc42a402099033a8a9100e448446400a3]
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 12000000 in
theorem odd_10_2_62 : Solved 10 3 true (complete 4 6 [912,848,720,480]) := by
  apply validated
    [0x14440446024a340cc1524e2280e32a48110106]
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 12000000 in
theorem odd_10_2_63 : Solved 10 3 true (complete 4 6 [774,792,736,480]) := by
  apply validated
    [0xc15246429c080a0aa2246730103094c9200e2,
     0xca08905490e0119044940138d42220e648c01,
     0xc251128004e5508e828d2030468094c438920,
     0xaa088e432403090ea32462281243044301d05,
     0x10a11469380241854639509008c408928194e0]
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 12000000 in
theorem odd_10_2_64 : Solved 10 3 true (complete 4 6 [788,792,736,480]) := by
  apply validated
    [0x142298e9410200a14331447024814192200ce5,
     0x2a38ca91180838d414a0861012720c40098a8,
     0x823a4c500c285a46638542280c820c29100a7,
     0xa710d49004c4488c03902828ce9090a832860,
     0x102315492040752082098e54802821869100a7,
     0x2a38d0921402384642a4c81014119ca900904,
     0x1060a867488a049c02094861a02a190c748045,
     0x2a30ce9214022182940ca710027524a418106,
     0x102518a3080e91852a410a23812011ca440c26,
     0x1443844549803404ca28c403a4c90888719500]
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 12000000 in
theorem odd_10_2_65 : Solved 10 3 true (complete 4 6 [792,792,736,480]) := by
  apply validated
    [0x2722868315200a4c72086801428518a410127]
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 12000000 in
theorem odd_10_2_66 : Solved 10 3 true (complete 4 6 [904,848,736,480]) := by
  apply validated
    [0x1460910748ca01192450d01014c22250008ca7,
     0xa8508243992050cc1291270088911c060a0a3,
     0x8a09d0610d20095271900640824499421a005,
     0xca2202711520504e3414c0488650a12621c02]
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 12000000 in
theorem odd_10_2_67 : Solved 10 3 true (complete 4 6 [912,848,736,480]) := by
  apply validated
    [0x67504a648804518881852029cc30a505208e0]
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 12000000 in
theorem odd_10_2_68 : Solved 10 3 true (complete 4 6 [912,864,736,480]) := by
  apply validated
    [0x1065044549c60520c4104053a4a919c24400c2]
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 12000000 in
theorem odd_10_2_69 : Solved 10 3 true (complete 4 6 [928,864,736,480]) := by
  apply validated
    [0x6652022494e028c2748888018672a82901046]
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 12000000 in
theorem odd_10_2 : Solved 10 3 true (complete 4 10 []) := by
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
  exact ⟨odd_10_2_0,odd_10_2_1,odd_10_2_2,odd_10_2_3,odd_10_2_4,odd_10_2_5,
    odd_10_2_6,odd_10_2_7,odd_10_2_8,odd_10_2_9,odd_10_2_10,odd_10_2_11,
    odd_10_2_12,odd_10_2_13,odd_10_2_14,odd_10_2_15,odd_10_2_16,odd_10_2_17,
    odd_10_2_18,odd_10_2_19,odd_10_2_20,odd_10_2_21,odd_10_2_22,odd_10_2_23,
    odd_10_2_24,odd_10_2_25,odd_10_2_26,odd_10_2_27,odd_10_2_28,odd_10_2_29,
    odd_10_2_30,odd_10_2_31,odd_10_2_32,odd_10_2_33,odd_10_2_34,odd_10_2_35,
    odd_10_2_36,odd_10_2_37,odd_10_2_38,odd_10_2_39,odd_10_2_40,odd_10_2_41,
    odd_10_2_42,odd_10_2_43,odd_10_2_44,odd_10_2_45,odd_10_2_46,odd_10_2_47,
    odd_10_2_48,odd_10_2_49,odd_10_2_50,odd_10_2_51,odd_10_2_52,odd_10_2_53,
    odd_10_2_54,odd_10_2_55,odd_10_2_56,odd_10_2_57,odd_10_2_58,odd_10_2_59,
    odd_10_2_60,odd_10_2_61,odd_10_2_62,odd_10_2_63,odd_10_2_64,odd_10_2_65,
    odd_10_2_66,odd_10_2_67,odd_10_2_68,odd_10_2_69,by simp⟩

set_option maxRecDepth 9000 in
set_option maxHeartbeats 12000000 in
theorem odd_10_3 : Solved 10 4 true (complete 2 10 []) := by
  apply validated
    [0x52066088a7480e428920320233090708c89014492802341cc4,
     0x4906a398201212608c88008a7408a649023380a249c6131008,
     0x3082a410602a488098a911c03385232a0861002918905018e4,
     0x1a4222a8864008941867004454900229c61418443a40130d05,
     0x480883844628c650a8e9100863952340486100a219c244a006,
     0x4184a0a48701487308281a4a00a4a201c834192409c60288c8,
     0x99033a445201432a40239828099051892401c2642444280e3,
     0x520c129c69200c148c0541047394640a4c0408a9090c718808,
     0x490ea08ca04192029c824186128d2121d06100c220d0548407]
  decide +kernel


end RowScan

open SimpleGraph LinearArboricityConjecture

theorem tenOddSubgraph {W : Type} [Fintype W] (G H : SimpleGraph W)
    [DecidableRel H.Adj] (sub : G ≤ H) (k : ℕ) (hn : Fintype.card W ≤ 10)
    (reg : ∀ v, (H.neighborSet v).ncard = 2*k+1) :
    HasLinearForestDecomposition G (k+1) :=
  if dense : Fintype.card W ≤ 2*(k+1) then
    Zigzag.decompose G (k+1) dense
  else
    letI : DecidableEq W := Classical.typeDecidableEq W
    have deg (v : W) : H.degree v = 2*k+1 :=
      (H.card_neighborFinset_eq_degree v).symm.trans
        ((Set.ncard_eq_toFinset_card' (H.neighborSet v)).symm.trans (reg v))
    have odd (v : W) : Odd (H.degree v) := ⟨k,deg v⟩
    have even : Even (Fintype.card W) := by
      simpa only [Finset.filter_true_of_mem (fun v _ => odd v), Finset.card_univ] using
        H.even_card_odd_degree_vertices
    have parity := Nat.even_iff.mp even
    have yes (x y : W) (edge : G.Adj x y) : decide (H.Adj x y) ≠ false :=
      fun he => (of_decide_eq_false he) (sub edge)
    have no (x y : W) (edge : G.Adj x y) : decide (Hᶜ.Adj x y) ≠ true :=
      fun he => (of_decide_eq_true he).2 (sub edge)
    by
      have possibilities : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases possibilities with rfl|rfl|rfl|rfl
      · exact (show Fintype.card W = 4 ∨ Fintype.card W = 6 ∨ Fintype.card W = 8 ∨ Fintype.card W = 10
          from by omega).elim
          (fun h => PathRanks.checked G H h deg yes RowScan.odd_4_0)
          (fun e => e.elim (fun h => PathRanks.checked G H h deg yes RowScan.odd_6_0)
            (fun u => u.elim (fun h => PathRanks.checked G H h deg yes RowScan.odd_8_0)
              (fun h => PathRanks.checked G H h deg yes RowScan.odd_10_0)))
      · exact (show Fintype.card W = 6 ∨ Fintype.card W = 8 ∨ Fintype.card W = 10 from by omega).elim
          (fun h => PathRanks.checked G H h deg yes RowScan.odd_6_1)
          (fun u => u.elim (fun h => PathRanks.checked G H h deg yes RowScan.odd_8_1)
            (fun h => PathRanks.checked G H h deg yes RowScan.odd_10_1))
      · exact (show Fintype.card W = 8 ∨ Fintype.card W = 10 from by omega).elim
          (fun h => PathRanks.checked G Hᶜ h (fun v => by rw [degree_compl,h,deg])
            no RowScan.odd_8_2)
          (fun h => PathRanks.checked G Hᶜ h (fun v => by rw [degree_compl,h,deg])
            no RowScan.odd_10_2)
      · exact have h : Fintype.card W = 10 := by omega
        PathRanks.checked G Hᶜ h (fun v => by rw [degree_compl,h,deg]) no RowScan.odd_10_3

theorem OMA.solution : OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_R2_H2_R1_H1_R1.H1 := by
  exact fun W _ H _ k hn h => tenOddSubgraph H H le_rfl k hn h
