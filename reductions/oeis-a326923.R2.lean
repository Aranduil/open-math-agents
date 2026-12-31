-- Credit: @sunidhiashtekar
import OMAStatements.S_oeis_a326923

/-!
For a closed orbit whose minimum exceeds 10^10, compare its odd-step
multipliers with 2 - 1/70710. The product around the cycle is one. This
gives a lower bound of 196049 moves for its least period. Separate
eventual periodicity, the finite initial interval, and these long cycles.
The original statement records the earlier finite test by Jim Nastos.
-/

namespace TriangularOrbit
open OMA.S_oeis_a326923

theorem tri_next (j : ℕ) : (j+1)*(j+1+1)/2 = j*(j+1)/2 + j + 1 := by
  have e : (j+1)*(j+1+1)=j*(j+1)+2*(j+1) := by ring
  rw [e]
  omega

theorem tri_ge (j : ℕ) : j ≤ j*(j+1)/2 := by
  induction j with
  | zero => decide
  | succ j ih => rw [tri_next]; omega

theorem gap_bound {x b : ℕ} (h : 2*b*b+b < x) :
    b*(x-largestTriBelow x) < x := by
  let T := fun t : ℕ => t*(t+1)/2
  let j := Nat.findGreatest (fun t => T t < x) x
  have base : T (2*b)=2*b*b+b := by
    dsimp [T]
    have e : 2*b*(2*b+1)=2*(2*b*b+b) := by ring
    rw [e]; omega
  have positive : 0<x := by omega
  have smaller : T j < x := Nat.findGreatest_spec (P := fun t => T t < x) (m:=0)
    (Nat.zero_le x) (by simpa [T] using positive)
  have high : 2*b≤j := Nat.le_findGreatest (P := fun t => T t < x)
    (by have g : 2*b≤T (2*b) := tri_ge (2*b); omega) (by simpa [base] using h)
  have next : x≤T (j+1) := by
    by_cases le : j+1≤x
    · exact Nat.le_of_not_gt (Nat.findGreatest_is_greatest (P := fun t => T t < x) (Nat.lt_succ_self j) le)
    · have g : j+1≤T (j+1) := tri_ge _; omega
  have g : x-T j≤j+1 := by
    have e : T (j+1)=T j+j+1 := tri_next _
    omega
  have bnd := Nat.mul_le_mul_left b g
  have a := Nat.mul_le_mul_right (j+1) high
  have q : b*(j+1) ≤ T j := by dsimp [T]; nlinarith [Nat.div_add_mod (j*(j+1)) 2, Nat.mod_lt (j*(j+1)) (by decide : 0<2)]
  change b*(x-T j)<x
  omega
end TriangularOrbit



namespace TriangularOrbit
open OMA.S_oeis_a326923

theorem odd_factor {x b : ℕ} (hb : 0<b) (hx : 2*b*b+b<x) (odd : x%2≠0) :
    2*(1-1/(2*(b:ℚ))) < (f x : ℚ)/x ∧ (f x : ℚ)/x < 2 := by
  have hx' : 0 < (x:ℚ) := by exact_mod_cast (show 0<x by omega)
  have hb' : 0 < (b:ℚ) := by exact_mod_cast hb
  have lt : largestTriBelow x < x := by
    unfold largestTriBelow
    exact Nat.findGreatest_spec (P:=fun t => t*(t+1)/2<x) (m:=0) (Nat.zero_le _) (by simp; omega)
  have gap := gap_bound hx
  have bound : (b:ℚ)*((x:ℚ)-(largestTriBelow x:ℚ)) < x := by
    rw [← Nat.cast_sub lt.le]
    exact_mod_cast gap
  have lt' : (largestTriBelow x:ℚ)<x := by exact_mod_cast lt
  simp only [f, if_neg odd,Nat.cast_add]
  constructor
  · apply (lt_div_iff₀ hx').mpr
    field_simp [hb'.ne'] at ⊢
    nlinarith
  · apply (div_lt_iff₀ hx').mpr
    linarith

theorem count_bound {a : ℚ} {o e N : ℕ} (ha : 0<a) (ha1 : a≤1)
    (test : 1 ≤ 2*a^N) (lo : (2*a)^o < (2:ℚ)^e) (up : (2:ℚ)^e < 2^o) :
    2*N+1 ≤ o+e := by
  have eo : e<o := by
    by_contra! he
    exact up.not_ge (pow_le_pow_right₀ (by norm_num) he)
  let d := o-e
  have ed : e+d=o := by dsimp [d]; omega
  have hd : 0<d := by dsimp [d]; omega
  have loss : (2:ℚ)^d*a^o < 1 := by
    apply (mul_lt_mul_iff_right₀ (show 0<(2:ℚ)^e by positivity)).mp
    rw [mul_one,← mul_assoc,← pow_add,ed,← mul_pow]
    exact lo
  have h : N*d<o := by
    by_contra! small
    have th := pow_le_pow_of_le_one ha.le ha1 small
    have enough : 1≤(2*a^N)^d := one_le_pow₀ test
    rw [mul_pow,← pow_mul] at enough
    exact loss.not_ge (enough.trans (mul_le_mul_of_nonneg_left th (by positivity)))
  by_cases nzero : N=0
  · omega
  have extra : 2*N+((d-1)*N)*2 ≤ 2*(N*d) := by
    have : d = d-1+1 := by omega
    conv_rhs => rw [this]
    ring_nf
    omega
  have many : d-1 ≤ (d-1)*N := by simpa using Nat.mul_le_mul_left (d-1) (show 1≤N by omega)
  omega

/-- Every cycle entirely above the triangular cutoff has at least 2*N+1 steps. -/
theorem cycle_period {x : ℕ → ℕ} {L b N : ℕ} (length : 0<L) (hb : 0<b)
    (large : ∀ i<L, 2*b*b+b<x i) (next : ∀ i<L, x (i+1)=f (x i))
    (closed : x L=x 0) (test : 1≤2*(1-1/(2*(b:ℚ)))^N) : 2*N+1≤L := by
  classical
  let a : ℚ := 1-1/(2*(b:ℚ))
  have br : 1 ≤ (b:ℚ) := by exact_mod_cast hb
  have ha : 0<a := by dsimp [a]; apply sub_pos.mpr; apply (div_lt_one₀ (by positivity)).mpr; linarith
  have ha1 : a≤1 := by
    dsimp [a]
    exact sub_le_self _ (by positivity)
  let S := Finset.range L
  let P := fun i => x i%2 ≠ 0
  let r := fun i => (x (i+1):ℚ)/(x i:ℚ)
  let m := fun i => if P i then 2*a else (1/2:ℚ)
  let M := fun i => if P i then 2 else (1/2:ℚ)
  have pos (i : ℕ) (hi : i<L) : 0<(x i:ℚ) := by
    exact_mod_cast (lt_of_le_of_lt (Nat.zero_le _) (large i hi))
  have bounds (i : ℕ) (hi : i ∈ S) :
      (P i → m i < r i ∧ r i < M i) ∧ (¬P i → m i=r i ∧ r i=M i) := by
    have hi' := Finset.mem_range.mp hi
    constructor
    · intro odd
      simpa only [m,M,r,if_pos odd,next i hi'] using odd_factor hb (large i hi') odd
    · intro even
      have ez : x i%2=0 := by simpa [P] using even
      have ne : x (i+1)=x i/2 := by simp [next i hi',f,ez]
      have halve : (x (i+1):ℚ)*2=(x i:ℚ) := by exact_mod_cast (show x (i+1)*2=x i by omega)
      have v : r i=1/2 := (div_eq_iff (pos i hi').ne').mpr (by linarith)
      simp [m,M,even,v]
  have telescope (k : ℕ) (hk : k≤L) : (x 0:ℚ) * ∏ i ∈ Finset.range k, r i = x k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ, ← mul_assoc, ih (by omega)]
      dsimp [r]
      field_simp [(pos k (by omega)).ne']
  have z : (∏ i ∈ S, r i) = 1 := by
    have eq := telescope L le_rfl
    rw [closed] at eq
    exact (mul_right_injective₀ (pos 0 length).ne') (by simpa [S] using eq)
  have existsOdd : ∃ i∈S, P i := by
    by_contra! none
    have eq : (∏ i ∈ S, r i)=(1/2:ℚ)^L := by
      calc
        _ = ∏ _i ∈ S, (1/2:ℚ) := Finset.prod_congr rfl (fun i hi => by
          simpa [M,none i hi] using ((bounds i hi).2 (none i hi)).2)
        _ = _ := by simp [S]
    have small : (1/2:ℚ)^L<1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
    linarith
  have lower : (∏ i ∈ S, m i) < ∏ i ∈ S, r i := by
    apply Finset.prod_lt_prod
    · intro i hi; dsimp [m]; split <;> positivity
    · intro i hi; by_cases h : P i
      · exact ((bounds i hi).1 h).1.le
      · exact ((bounds i hi).2 h).1.le
    · obtain ⟨i,hi,h⟩ := existsOdd; exact ⟨i,hi,((bounds i hi).1 h).1⟩
  have upper : (∏ i ∈ S, r i) < ∏ i ∈ S, M i := by
    apply Finset.prod_lt_prod
    · intro i hi; by_cases h : P i
      · exact lt_trans (by simp [m,h]; positivity) ((bounds i hi).1 h).1
      · rw [((bounds i hi).2 h).2]; simp [M,h]
    · intro i hi; by_cases h : P i
      · exact ((bounds i hi).1 h).2.le
      · exact ((bounds i hi).2 h).2.le
    · obtain ⟨i,hi,h⟩ := existsOdd; exact ⟨i,hi,((bounds i hi).1 h).2⟩
  let o := (S.filter P).card
  let e := (S.filter (fun i => ¬P i)).card
  have sum : o+e=L := by simpa [o,e,S] using S.card_filter_add_card_filter_not (p:=P)
  rw [z] at lower upper
  have formula (q : ℚ) : (∏ i ∈ S, if P i then q else (1/2:ℚ))=q^o/(2:ℚ)^e := by
    rw [Finset.prod_ite (s:=S) (p:=P) (fun _ => q) (fun _ => (1/2:ℚ))]
    simp [o,e,div_eq_mul_inv]
  rw [show (∏ i ∈ S, m i)=(2*a)^o/(2:ℚ)^e from formula (2*a)] at lower
  rw [show (∏ i ∈ S, M i)=(2:ℚ)^o/(2:ℚ)^e from formula 2] at upper
  rw [← sum]
  apply count_bound ha ha1 test
  · simpa using (div_lt_iff₀ (show 0<(2:ℚ)^e by positivity)).mp lower
  · simpa using (lt_div_iff₀ (show 0<(2:ℚ)^e by positivity)).mp upper

end TriangularOrbit

namespace OMA.R_oeis_a326923_R2
open OMA.S_oeis_a326923

private theorem threshold : (1:ℚ)≤2*(1-1/(2*(70710:ℚ)))^98024 := by
  have num : (141420:ℕ)^98024 ≤ 2*141419^98024 := by decide +kernel
  rw [show (1-1/(2*(70710:ℚ)))=141419/141420 by norm_num,div_pow,← mul_div_assoc]
  apply (le_div_iff₀ (by positivity)).mpr
  simp only [one_mul]
  exact_mod_cast num

def H1 : Prop := ∀ n : ℕ, 0<n → ∃ a l : ℕ, 0<l ∧ f^[l] (f^[a] n)=f^[a] n
def H2 : Prop := ∀ n : ℕ, 0<n → n≤10000000000 → ∃ k : ℕ, f^[k] n=1 ∨ f^[k] n=9
def H3 : Prop := ∀ n L : ℕ, 0<n → 196049≤L → f^[L] n=n →
  (∀ j, 0<j → j<L → f^[j] n≠n) → ∃ i<L, f^[i] n≤10000000000

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a326923.main := by
  intro periodic small long n hn
  have step_pos (v : ℕ) (hv : 0<v) : 0<f v := by
    unfold f
    split <;> omega
  have pos (v k : ℕ) (hv : 0<v) : 0<f^[k] v := by
    induction k with
    | zero => exact hv
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact step_pos _ ih
  obtain ⟨a,l,hl,hreturn⟩ := periodic n hn
  let v := f^[a] n
  have returns : ∃ j : ℕ, 0<j ∧ f^[j] v=v := ⟨l,hl,hreturn⟩
  let L := Nat.find returns
  have minimal := Nat.find_spec returns
  change 0<L ∧ f^[L] v=v at minimal
  have first (j : ℕ) (hj : 0<j) (before : j<L) : f^[j] v ≠ v :=
    fun hit => Nat.find_min returns before ⟨hj,hit⟩
  have visit : ∃ i<L, f^[i] v≤10000000000 := by
    by_contra! avoid
    have big (i : ℕ) (hi : i<L) : 2*70710*70710+70710 < f^[i] v := by
      have h := avoid i hi
      omega
    have len := TriangularOrbit.cycle_period (x:=fun i => f^[i] v) minimal.1
      (by decide : 0<70710) big (fun i _ => Function.iterate_succ_apply' f i v)
      (by simpa using minimal.2) threshold
    obtain ⟨i,hi,reach⟩ := long v L (pos n a hn) len minimal.2 first
    exact (avoid i hi).not_ge reach
  obtain ⟨i,_,hi⟩ := visit
  obtain ⟨k,hk⟩ := small _ (pos v i (pos n a hn)) hi
  exact ⟨k+i+a,by simpa only [Function.iterate_add_apply,v] using hk⟩
end OMA.R_oeis_a326923_R2
