import OMAReductions.R_oeis_a282585_R2

-- Credit: @retiredrats
-- Lower cover from explicit squarefree palindromes. The reverse bound
-- enumerates every palindrome passing trial square-divisor tests.
namespace Tiny282
open OMA.S_oeis_a282585

def ds : ℕ → ℕ → List ℕ :=
  Nat.rec (fun _ => []) (fun _ f n => if n = 0 then [] else n%10 :: f (n/10))

theorem digits (k n : ℕ) (h : n < 10^k) : ds k n = Nat.digits 10 n := by
  induction k generalizing n with
  | zero =>
    rw [pow_zero] at h
    rw [show n=0 by omega,Nat.digits_zero]
    rfl
  | succ k ih =>
    change (if n=0 then [] else n%10 :: ds k (n/10)) = _
    by_cases e : n=0
    · simp [e]
    rw [if_neg e, Nat.digits_eq_cons_digits_div (by decide : 1<10) e,
      ih _ (by rw [pow_succ] at h; omega)]

def block : ℕ → ℕ → ℕ :=
  Nat.rec (fun a => a + 1) (fun k recu a => recu a * recu (a + 2^k))

theorem dvdBlock (k a d : ℕ) (hl : a < d) (hu : d ≤ a + 2^k) : d ∣ block k a := by
  induction k generalizing a with
  | zero =>
    rw [pow_zero] at hu
    have : d = a+1 := by omega
    rw [this]
    exact dvd_refl _
  | succ k ih =>
    change d ∣ block k a * block k (a + 2^k)
    rw [pow_succ] at hu
    by_cases h : d ≤ a + 2^k
    · exact dvd_mul_of_dvd_left (ih a hl h) _
    · exact dvd_mul_of_dvd_right (ih _ (by omega) (by omega)) _

def depth (n : ℕ) :=
  if n ≤ 3 then 1 else if n < 16 then 2 else if n < 256 then 4 else
  if n < 65536 then 8 else if n < 16777216 then 12 else 16

def checkP (p : ℕ) : Bool :=
  decide (p = 2 ∨ (2 ≤ p ∧ p ≤ 2^(depth p) * 2^(depth p) ∧ Nat.gcd p (block (depth p) 0) = 1))

theorem checkedPrime (p : ℕ) (h : checkP p = true) : p.Prime := by
  unfold checkP at h
  rw [decide_eq_true_eq] at h
  rcases h with rfl|h
  · exact Nat.prime_two
  refine Nat.prime_def_le_sqrt.mpr ⟨h.1, ?_⟩
  intro d hl hu hd
  have hv : d ≤ 2^(depth p) := by
    have hp := (Nat.le_sqrt.mp hu).trans h.2.1
    by_contra hn
    exact (not_lt.mpr hp) (Nat.mul_self_lt_mul_self (by omega))
  exact Nat.not_coprime_of_dvd_of_dvd hl hd (dvdBlock (depth p) 0 d (by omega) (by omega)) h.2.2

def valid (F : List ℕ) : Bool :=
  let n := F.prod
  F.all checkP && decide F.Nodup && decide (0<n ∧ n<10^10) &&
    decide ((ds 10 n).reverse = ds 10 n)

theorem decode {F : List ℕ} (h : valid F = true) : IsSquarefreePalindrome F.prod := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨p,nd⟩,lo,hi⟩,eq⟩ := h
  rw [digits _ _ hi] at eq
  have perm := Nat.primeFactorsList_unique (show F.prod = F.prod from rfl)
    (fun x hx => checkedPrime x (p x hx))
  exact ⟨lo,(Nat.squarefree_iff_nodup_primeFactorsList lo.ne').mpr (perm.nodup_iff.mp nd),eq⟩

def add (v offset : ℕ) : List (List ℕ) → ℕ :=
  List.foldr (fun f z => z ||| (v <<< (f.prod - offset))) 0

theorem readAdd {L : List (List ℕ)} {v offset n : ℕ}
    (validL : ∀ f ∈ L, valid f = true ∧ offset ≤ f.prod)
    (h : (add v offset L).testBit n = true) :
    ∃ f ∈ L, IsSquarefreePalindrome f.prod ∧ ∃ r : ℕ, v.testBit r = true ∧ r+f.prod=n+offset := by
  induction L with
  | nil => change (0:ℕ).testBit n=true at h; simp at h
  | cons a L ih =>
    change (add v offset L ||| (v <<< (a.prod-offset))).testBit n = true at h
    rw [Nat.testBit_lor,Bool.or_eq_true,Nat.testBit_shiftLeft,Bool.and_eq_true,
      decide_eq_true_eq] at h
    rcases h with h|⟨l,e⟩
    · obtain ⟨f,m,g⟩ := ih (fun x hx => validL x (List.mem_cons_of_mem _ hx)) h
      exact ⟨f,List.mem_cons_of_mem _ m,g⟩
    · have ha := validL a List.mem_cons_self
      exact ⟨a,List.mem_cons_self,decode ha.1,n-(a.prod-offset),e,by omega⟩

theorem bitOne {i : ℕ} (h : (1:ℕ).testBit i=true) : i=0 := by
  change ((2:ℕ)^0).testBit i=true at h
  rw [Nat.testBit_two_pow,decide_eq_true_eq] at h
  exact h.symm



def A : List (List ℕ) :=
  [[],[2],[3],[5],[2,3],[7],[11],[2,11],
    [3,11],[5,11],[2,3,11],[7,11],[101],[3,37],[131],[3,47],
    [151],[7,23],[181],[191],[2,101],[2,3,37],[2,131],[2,3,47],
    [3,101],[313],[17,19],[353],[373],[383],[3,131],[2,7,31],
    [2,227],[2,3,79],[2,13,19],[5,101],[5,103],[5,107],[5,109],[3,5,37],
    [5,113],[5,7,17],[2,3,101],[2,313],[2,17,19],[7,101],[3,239],[727],
    [11,67],[757],[13,59],[3,7,37],[787],[797],[2,409],[2,419],
    [2,3,11,13],[2,439],[2,449],[919],[929],[3,313],[13,73],[7,137],
    [3,17,19],[11,89],[23,43],[7,11,13],[11,101],[3,11,37],[11,131],[3,11,47],
    [11,151],[7,11,23],[11,181],[2,7,11,13],[2,11,101],[2,3,11,37],[2,11,131],[3,7,11,13],
    [11,283],[11,293],[3,11,101],[11,313],[11,17,19],[11,353],[2,11,197],[2,7,11,31]]

def forbidden : List ℕ := [48,52,53,54,92,96,97,98,131,1098,1411,1492,4914,4964,4975]
def mask (L : List ℕ) := L.foldr (fun i b => b ||| (1 <<< i)) 0
def win := ((1 <<< 4973)-1) <<< 3
def low := add (add (add 1 0 A) 0 A) 0 A

def test (n : ℕ) : ℕ → Bool :=
  Nat.rec true (fun i b => decide (n%((i+2)*(i+2)) ≠ 0) && b)
def allow (n : ℕ) :=
  decide (0<n) && decide ((ds 4 n).reverse = ds 4 n) && test n 69
def outer (v : ℕ) : ℕ → ℕ :=
  Nat.rec 0 (fun i s => if allow i then s ||| (v <<< i) else s)
def high := outer (outer (outer 1 4976) 4976) 4976

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
theorem accept : A.all valid = true ∧ ((low ||| mask forbidden) &&& win) = win := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 18000000 in
theorem reject : (high &&& mask forbidden) = 0 := by decide +kernel

theorem eligible {n : ℕ} (h : IsSquarefreePalindrome n) (u : n<4976) : allow n = true := by
  have testOK (k : ℕ) : test n k = true := by
    induction k with
    | zero => rfl
    | succ k ih =>
      change (decide (n%((k+2)*(k+2)) ≠ 0) && test n k) = true
      rw [Bool.and_eq_true,decide_eq_true_eq]
      exact ⟨fun e => by
        have := Nat.isUnit_iff.mp (h.2.1 (k+2) (Nat.dvd_of_mod_eq_zero e))
        omega,ih⟩
  rw [allow,digits 4 n (by omega),Bool.and_eq_true,Bool.and_eq_true,
    decide_eq_true_eq,decide_eq_true_eq]
  exact ⟨⟨h.1,h.2.2⟩,testOK _⟩

theorem insertBit (v k n i : ℕ) (hi : i<k) (ok : allow i=true) (h : v.testBit n=true) :
    (outer v k).testBit (n+i)=true := by
  induction k with
  | zero => omega
  | succ k ih =>
    change (if allow k then outer v k ||| (v <<< k) else outer v k).testBit _ = true
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with l|rfl
    · split
      · rw [Nat.testBit_lor,Bool.or_eq_true]
        exact Or.inl (ih l)
      · exact ih l
    · rw [if_pos ok,Nat.testBit_lor,Bool.or_eq_true,Nat.testBit_shiftLeft,
        Bool.and_eq_true,decide_eq_true_eq,Nat.add_sub_cancel]
      exact Or.inr ⟨by omega,h⟩

theorem maskBit (L : List ℕ) (n : ℕ) : (mask L).testBit n=true ↔ n ∈ L := by
  induction L with
  | nil => simp [mask]
  | cons a L ih =>
    change (mask L ||| (1 <<< a)).testBit n=true ↔ n ∈ a :: L
    rw [Nat.testBit_lor,Bool.or_eq_true,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow,
      decide_eq_true_eq,ih,List.mem_cons,or_comm,eq_comm (a:=a)]

theorem forbiddenIff (n : ℕ) : n ∈ forbidden ↔
    n ∈ ({48,52,53,54,92,96,97,98,131,1098,1411,1492,4914,4964,4975} : Finset ℕ) := by
  simp [forbidden]

theorem window (a b n : ℕ) (l : a ≤ n) (u : n < a+b) :
    ((((1:ℕ) <<< b)-1) <<< a).testBit n=true := by
  rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,Nat.shiftLeft_eq,
    one_mul,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
  omega

end Tiny282
open Tiny282

theorem OMA.solution : OMA.R_oeis_a282585_R2.H1 := by
  intro n l u
  rw [← forbiddenIff]
  constructor
  · rintro ⟨a,b,c,ha,hb,hc,e⟩ m
    have va := insertBit 1 4976 0 a (by omega) (eligible ha (by omega)) (by decide)
    have vb := insertBit _ 4976 _ b (by omega) (eligible hb (by omega)) va
    have vc := insertBit _ 4976 _ c (by omega) (eligible hc (by omega)) vb
    rw [zero_add,e] at vc
    have h : (high &&& mask forbidden).testBit n=true := by
      rw [Nat.testBit_land,Bool.and_eq_true]
      exact ⟨vc,(maskBit _ _).mpr m⟩
    rw [reject,Nat.zero_testBit] at h
    contradiction
  · intro ok
    have hit : win.testBit n=true := window 3 4973 n l u
    rw [←accept.2,Nat.testBit_land,Bool.and_eq_true,Nat.testBit_lor,Bool.or_eq_true,
      maskBit] at hit
    have va (f : List ℕ) (hf : f ∈ A) : valid f=true ∧ 0 ≤ f.prod :=
      ⟨List.all_eq_true.mp accept.1 _ hf,Nat.zero_le _⟩
    obtain ⟨a,_,ha,i,hi,e⟩ := readAdd va (hit.1.resolve_right ok)
    obtain ⟨b,_,hb,j,hj,g⟩ := readAdd va hi
    obtain ⟨c,_,hc,k,hk,f⟩ := readAdd va hj
    have := bitOne hk
    exact ⟨a.prod,b.prod,c.prod,ha,hb,hc,by omega⟩
