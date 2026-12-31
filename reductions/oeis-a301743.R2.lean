import OMAStatements.S_oeis_a301743
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Log
import Mathlib.Tactic

/-!
# A301743. Decimal growth and an upper bound for doubling

Credit: Liuning Peng (@Magicalliuning), assisted by OpenAI Codex (GPT-6).
Question by Eric Angelini and Jean-Marc Falcoz, https://oeis.org/A301743.
Statement by Sudharsan Rajendiran. The decimal windows are from #400065.
The power-scale growth question is from #385781.
The proof of validity from a nonempty class is due to @qxy2003.
The guarded cut proof is extracted from #400065, adapting #385781 by
@bjquinn after @brennanmceachran and @qxy2003. Apache-2.0.

Both hypotheses count actual values. No prefix, suffix or ordering
condition occurs in either one. The second hypothesis only limits
upward deviations on doubling at powers of two.
It makes no assumption about a lower bound for doubling, the existence
of a density, the frequency of suffix shifts or a missing term.
A hole would force repeated upward deviations on the dyadic grid.
Neither growth hypothesis has been established on the actual sequence.
-/

namespace OMA.R_oeis_a301743_R2
open OMA.S_oeis_a301743
open scoped Classical

/-- No fixed exponential loss in the number of distinct attained values
at decimal scales. The cutoff is exclusive. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, IsLexEarliest a →
    let H := fun X : ℕ => ((Finset.range X).filter (fun x => ∃ i, a i=x)).card
    ∀ k : ℕ, 0 < k → ∀ C : ℕ, ∃ r : ℕ, C*(10^k-1)^r < H (10^(k*r))

/-- No persistent upward overshoot on doubling. Only counts below
successive powers of two are used. No bound on downward jumps. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, IsLexEarliest a →
    let H := fun X : ℕ => ((Finset.range X).filter (fun x => ∃ i, a i=x)).card
    ∀ L : ℕ, ∃ J, ∀ j ≥ J, L * H (2^(j+1)) ≤ (2*L+1)*H (2^j)

/-- A power of the larger integer eventually overtakes ten times
the corresponding power of the smaller integer. All estimates are integral. -/
theorem crosses {a b : ℕ} (hb : 0 < b) (hlt : b < a) :
    ∃ s : ℕ, a^s < 10*b^s ∧ 10*b^(s+1) ≤ a^(s+1) := by
  have grow (n : ℕ) : (b+n)*b^n ≤ b*a^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        (b+(n+1))*b^(n+1) ≤ (b+n)*b^n*(b+1) := by
          rw [pow_succ]
          nlinarith [Nat.zero_le (n*b^n)]
        _ ≤ b*a^n*a := Nat.mul_le_mul ih hlt
        _ = b*a^(n+1) := by rw [pow_succ, Nat.mul_assoc]
  have ex : ∃ n : ℕ, 10*b^n ≤ a^n := by
    refine ⟨9*b,Nat.le_of_mul_le_mul_left ?_ hb⟩
    have h := grow (9*b)
    convert h using 1
    ring
  have h := Nat.find_spec ex
  have p : 0 < Nat.find ex := by
    by_contra! z
    rw [show Nat.find ex = 0 by omega] at h
    simp at h
  refine ⟨Nat.find ex - 1,lt_of_not_ge (Nat.find_min ex (by omega)),?_⟩
  rwa [Nat.sub_add_cancel p]

/-- Two normalized mantissas in the same one-out-of-p bucket differ
by a factor strictly smaller than (p+1)/p. -/
theorem close_bucket {p a b c d : ℕ} (hb : 0 < b) (hd : 0 < d) (hc : d ≤ c)
    (eq : p*a/b = p*c/d) :
    p*(a*d) < (p+1)*(c*b) := by
  have lo : p*a < (p*c/d+1)*b := by
    rw [←eq]
    exact (Nat.div_lt_iff_lt_mul hb).mp (Nat.lt_succ_self _)
  have hi : (p*c/d+1)*d ≤ (p+1)*c := by
    rw [Nat.add_mul,Nat.add_mul p 1,one_mul,one_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self _ _) hc
  calc
    p*(a*d) = p*a*d := (Nat.mul_assoc _ _ _).symm
    _ < (p*c/d+1)*b*d := Nat.mul_lt_mul_of_pos_right lo hd
    _ = (p*c/d+1)*d*b := by ring
    _ ≤ (p+1)*c*b := Nat.mul_le_mul_right b hi
    _ = (p+1)*(c*b) := Nat.mul_assoc _ _ _

/-- Pure integer approximation from below. In particular the equality
at the right endpoint is excluded. -/
theorem powers_below (p : ℕ) (hp : 0 < p) :
    ∃ u v : ℕ, 0 < v ∧ 2^u < 10^v ∧ p*10^v < (p+1)*2^u := by
  let d := fun i : ℕ => Nat.log 10 (2^i)
  let f := fun i : ℕ => p*2^i / 10^(d i)
  have spec (i : ℕ) : 10^(d i) ≤ 2^i ∧ 2^i < 10^(d i+1) :=
    (Nat.log_eq_iff (.inr ⟨by decide,by positivity⟩)).mp rfl
  have bound (i : ℕ) : f i < p*10 := by
    apply (Nat.div_lt_iff_lt_mul (by positivity : 0<10^(d i))).mpr
    rw [Nat.mul_assoc,←pow_succ']
    exact Nat.mul_lt_mul_of_pos_left (spec i).2 hp
  have ex : ∃ i j : ℕ, i < j ∧ f i = f j := by
    by_contra! no
    let S := Finset.range (p*10+1)
    have inj : Function.Injective f := by
      intro i j h
      rcases lt_trichotomy i j with hlt|he|hgt
      · exact (no i j hlt h).elim
      · exact he
      · exact (no j i hgt h.symm).elim
    have sub : S.image f ⊆ Finset.range (p*10) := by
      intro y hy
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_range.mpr (bound i)
    have h := Finset.card_le_card sub
    rw [Finset.card_image_of_injective S inj,Finset.card_range] at h
    simp at h
  obtain ⟨i,j,ij,e⟩ := ex
  have dm : d i ≤ d j := by
    by_contra! h
    exact (spec j).2.not_ge ((Nat.pow_le_pow_right (by decide : 0<10) h).trans
      ((spec i).1.trans (Nat.pow_le_pow_right (by decide) ij.le)))
  let u := j-i
  let v := d j-d i
  have hu : 0 < u := by unfold u; omega
  have ej : 2^j = 2^i*2^u := by rw [←pow_add,show i+u=j by unfold u;omega]
  have ed : 10^(d j) = 10^(d i)*10^v := by
    rw [←pow_add,show d i+v=d j by unfold v;omega]
  have lo : p*10^v < (p+1)*2^u := by
    have h := close_bucket (by positivity : 0 < 10^(d i)) (by positivity : 0 < 10^(d j)) (spec j).1 e
    rw [ej,ed] at h
    suffices g : (2^i*10^(d i)) * (p*10^v) < (2^i*10^(d i)) * ((p+1)*2^u) by
      exact Nat.lt_of_mul_lt_mul_left g
    convert h using 1 <;> ring
  have hi : p*2^u < (p+1)*10^v := by
    have h := close_bucket (by positivity : 0 < 10^(d j)) (by positivity : 0 < 10^(d i)) (spec i).1 e.symm
    rw [ej,ed] at h
    suffices g : (2^i*10^(d i)) * (p*2^u) < (2^i*10^(d i)) * ((p+1)*10^v) by
      exact Nat.lt_of_mul_lt_mul_left g
    convert h using 1 <;> ring
  have neq : 2^u ≠ 10^v := by
    intro h
    by_cases z : v=0
    · rw [z,pow_zero] at h
      exact (one_lt_pow₀ (by decide : 1 < (2:ℕ)) hu.ne').ne' h
    have dvd : 5 ∣ 2^u := h.symm ▸ dvd_pow (by decide : (5:ℕ) ∣ 10) z
    exact (by decide : ¬ (5:ℕ) ∣ 2) ((by decide : Nat.Prime 5).dvd_of_dvd_pow dvd)
  rcases lt_or_gt_of_ne neq with lt|gt
  · refine ⟨u,v,?_,lt,lo⟩
    by_contra! z
    rw [show v=0 by omega,pow_zero] at lt
    have : 0 < 2^u := by positivity
    omega
  obtain ⟨s,hs,ht⟩ := crosses (by positivity) gt
  refine ⟨u*s,v*s+1,by omega,?_,?_⟩
  · rw [pow_succ',pow_mul,pow_mul]
    exact hs
  rw [pow_succ',pow_mul,pow_mul]
  suffices g : p*(10*(10^v)^s)*10^v < (p+1)*(2^u)^s*10^v by
    exact Nat.lt_of_mul_lt_mul_right g
  calc
    p*(10*(10^v)^s)*10^v = p*(10*(10^v)^(s+1)) := by rw [pow_succ];ring
    _ ≤ p*(2^u)^(s+1) := Nat.mul_le_mul_left _ ht
    _ = (2^u)^s*(p*2^u) := by rw [pow_succ];ring
    _ < (2^u)^s*((p+1)*10^v) := Nat.mul_lt_mul_of_pos_left hi (by positivity)
    _ = (p+1)*(2^u)^s*10^v := by ring

/-- For positive p there is a ratio D/B = 2^u / 10^v below one
whose square is at least p/(p+1). -/
theorem near_square (p : ℕ) :
    ∃ u v : ℕ, 0 < v ∧ 2^u < 10^v ∧ p*(10^v)^2 ≤ (p+1)*(2^u)^2 := by
  let q := 2*p+1
  obtain ⟨u,v,hv,hlt,h⟩ := powers_below q (by unfold q;omega)
  refine ⟨u,v,hv,hlt,?_⟩
  have aux : p*(q+1)^2 ≤ (p+1)*q^2 := by unfold q; nlinarith
  apply Nat.le_of_mul_le_mul_left _ (by unfold q;positivity : 0 < q^2)
  calc
    q^2*(p*(10^v)^2) = p*(q*10^v)^2 := by ring
    _ ≤ p*((q+1)*2^u)^2 := Nat.mul_le_mul_left p (Nat.pow_le_pow_left h.le _)
    _ = p*(q+1)^2*(2^u)^2 := by ring
    _ ≤ (p+1)*q^2*(2^u)^2 := Nat.mul_le_mul_right _ aux
    _ = q^2*((p+1)*(2^u)^2) := by ring

/-- A bounded number of decimal shifts brings two comparable dyadic
and decimal cutoffs into the same missing interval, at every starting
scale. The bound is chosen before the scale. -/
theorem align (p u v : ℕ) (hp : 0 < p) (lt : 2^u < 10^v)
    (near : p*(10^v)^2 ≤ (p+1)*(2^u)^2) :
    ∃ w : ℕ, ∀ n : ℕ, ∃ j k : ℕ, n ≤ j ∧ 10^n ≤ 2^j ∧ 2^j ≤ 10^(n+w) ∧
      p*10^k ≤ 2^(j+u) ∧ 2^j*10^v ≤ (p+1)*10^k := by
  let B := 10^v
  let D := 2^u
  obtain ⟨s,_,cross⟩ := crosses (by positivity) lt
  let m := s+1
  refine ⟨p+v*m,?_⟩
  intro n
  let X := (p+1)*10^n
  let l := Nat.log 2 X
  let T := 2^(l+1)
  have hX : 0 < X := by unfold X;positivity
  have hs : 2^l ≤ X ∧ X < T :=
    (Nat.log_eq_iff (.inr ⟨by decide,hX.ne'⟩)).mp rfl
  have hi : T ≤ 2*X := by unfold T; rw [pow_succ']; exact Nat.mul_le_mul_left _ hs.1
  have at_m : T*D^m ≤ X*B^m := by
    calc
      T*D^m ≤ 2*X*D^m := Nat.mul_le_mul_right _ hi
      _ ≤ X*(10*D^m) := by nlinarith [Nat.zero_le (X*D^m)]
      _ ≤ X*B^m := Nat.mul_le_mul_left _ cross
  have ex : ∃ i : ℕ, T*D^i ≤ X*B^i := ⟨m,at_m⟩
  let i := Nat.find ex
  have im : i ≤ m := Nat.find_min' ex at_m
  have le : T*D^i ≤ X*B^i := Nat.find_spec ex
  have pos : 0 < i := by
    by_contra! h
    rw [show i=0 by omega,pow_zero,pow_zero,mul_one,mul_one] at le
    exact hs.2.not_ge le
  let r := i-1
  have ir : i = r+1 := by unfold r;omega
  have prev : X*B^r < T*D^r := lt_of_not_ge (Nat.find_min ex (by change r < i; omega))
  let j := l+1+u*i
  let k := n+v*(i+1)
  have dy : 2^j = T*D^i := by unfold j T D; rw [pow_add 2 (l+1),pow_mul]
  have de : 10^k = 10^n*B^(i+1) := by unfold k B;rw [pow_add,pow_mul]
  have low : p*10^k ≤ 2^(j+u) := by
    rw [pow_add 2 j,dy,de,ir]
    calc
      p*(10^n*B^(r+1+1)) = 10^n*B^r*(p*B^2) := by ring
      _ ≤ 10^n*B^r*((p+1)*D^2) := Nat.mul_le_mul_left _ near
      _ = X*B^r*D^2 := by unfold X;ring
      _ ≤ T*D^r*D^2 := Nat.mul_le_mul_right _ prev.le
      _ = T*D^(r+1)*2^u := by change _ = T*D^(r+1)*D;ring
  have high : 2^j*10^v ≤ (p+1)*10^k := by
    rw [dy,de,pow_succ B i,←Nat.mul_assoc (p+1) (10^n),←Nat.mul_assoc ((p+1)*10^n) (B^i)]
    exact Nat.mul_le_mul_right _ le
  have lower : 10^n ≤ 2^j := by
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 2^u)
    rw [←pow_add 2 j u]
    refine le_trans ?_ low
    rw [de]
    have bd : D ≤ B^(i+1) := le_trans lt.le (Nat.le_self_pow (by omega : i+1 ≠ 0) _)
    exact (Nat.mul_le_mul_left (10^n) bd).trans (Nat.le_mul_of_pos_left _ hp)
  have nj : n ≤ j := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    ((Nat.pow_le_pow_left (by decide : (2:ℕ) ≤ 10) n).trans lower)
  refine ⟨j,k,nj,lower,?_,low,high⟩
  rw [dy]
  calc
    T*D^i ≤ X*B^i := le
    _ ≤ X*B^m := Nat.mul_le_mul_left X (Nat.pow_le_pow_right (by unfold B;positivity) im)
    _ ≤ (10^p*10^n)*B^m := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (show p+1 ≤ 10^p from Nat.lt_pow_self (by decide)))
    _ = 10^(n+(p+v*m)) := by unfold B;rw [pow_add 10 n,pow_add 10 p,pow_mul];ring

/-- For any fixed number of doublings the upper estimate retains
arbitrarily small relative error, with no convergence assumption. -/
theorem chain (F : ℕ → ℕ)
    (upper : ∀ L : ℕ, ∃ J, ∀ j ≥ J, L*F (2^(j+1)) ≤ (2*L+1)*F (2^j))
    (u L : ℕ) : ∃ J, ∀ j ≥ J, L*F (2^(j+u)) ≤ (L*2^u+1)*F (2^j) := by
  induction u generalizing L with
  | zero =>
    refine ⟨0,fun j _ => ?_⟩
    rw [Nat.add_zero,pow_zero,mul_one]
    exact Nat.mul_le_mul_right _ (Nat.le_succ _)
  | succ u ih =>
    let C := 3*L*2^u+1
    obtain ⟨N,hN⟩ := ih (3*L)
    obtain ⟨M,hM⟩ := upper C
    refine ⟨N+M,?_⟩
    intro j hj
    have h : 3*L*F (2^(j+u)) ≤ C*F (2^j) := hN j (by omega)
    have g := hM (j+u) (by omega)
    rw [←Nat.add_assoc j u 1]
    apply Nat.le_of_mul_le_mul_left _ (by unfold C;positivity : 0 < 3*C)
    calc
      3*C*(L*F (2^(j+u+1))) = 3*L*(C*F (2^(j+u+1))) := by ring
      _ ≤ 3*L*((2*C+1)*F (2^(j+u))) := Nat.mul_le_mul_left _ g
      _ = (2*C+1)*(3*L*F (2^(j+u))) := by ring
      _ ≤ (2*C+1)*(C*F (2^j)) := Nat.mul_le_mul_left _ h
      _ = 3*C*((L*2^(u+1)+1)*F (2^j)) := by unfold C;ring

theorem discard {P : ℕ → Prop} (closed : ∀ x, P x → P (x/10))
    {x : ℕ} (hx : P x) (k : ℕ) : P (x/10^k) := by
  induction k with
  | zero => simpa
  | succ k ih =>
    have h := closed _ ih
    rwa [Nat.div_div_eq_div_mul, ←pow_succ] at h

theorem count_mono (P : ℕ → Prop) {x y : ℕ} (h : x ≤ y) :
    ((Finset.range x).filter P).card ≤ ((Finset.range y).filter P).card := by
  apply Finset.card_le_card
  intro z hz
  simp only [Finset.mem_filter,Finset.mem_range] at hz ⊢
  exact ⟨hz.1.trans_le h,hz.2⟩

/-- The lost descendants below Y are a subset of those below Z. -/
theorem lost_mono (P : ℕ → Prop) (closed : ∀ x, P x → P (x/10))
    {Y Z : ℕ} (le : Y ≤ Z) (v : ℕ) :
    let A := fun x => ((Finset.range x).filter P).card
    A (Z*10^v) + A Y * 10^v ≤ A (Y*10^v) + A Z * 10^v := by
  intro A
  let S := fun x => (Finset.range x).filter P
  let T := ((S Z \ S Y) ×ˢ Finset.range (10^v))
  have sub : S (Z*10^v) ⊆ S (Y*10^v) ∪ T.image (fun t => t.2 + 10^v*t.1) := by
    intro x hx
    obtain ⟨h,hp⟩ := Finset.mem_filter.mp hx
    have l := (Nat.div_lt_iff_lt_mul (by positivity : 0<10^v)).mpr (Finset.mem_range.mp h)
    by_cases e : x < Y*10^v
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr e,hp⟩)
    apply Finset.mem_union_right
    have no : x / 10^v ∉ S Y := by
      intro m
      exact e ((Nat.div_lt_iff_lt_mul (by positivity : 0<10^v)).mp
        (Finset.mem_range.mp (Finset.mem_filter.mp m).1))
    exact Finset.mem_image.mpr ⟨(x/10^v,x%10^v),Finset.mem_product.mpr
      ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr l,discard closed hp v⟩,no⟩,
        Finset.mem_range.mpr (Nat.mod_lt _ (by positivity))⟩,Nat.mod_add_div x _⟩
  have h := (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left Finset.card_image_le _))
  have incl : S Y ⊆ S Z := by
    intro t ht
    simp only [S, Finset.mem_filter, Finset.mem_range] at ht ⊢
    exact ⟨ht.1.trans_le le,ht.2⟩
  unfold T at h
  rw [Finset.card_product,Finset.card_range,Finset.card_sdiff_of_subset incl] at h
  have add := Nat.sub_add_cancel (Finset.card_le_card incl)
  change (S (Z*10^v)).card + (S Y).card * 10^v ≤ (S (Y*10^v)).card + (S Z).card * 10^v
  have he := congrArg (fun i => i*10^v) add
  rw [Nat.add_mul] at he
  omega

/-- Near-maximal decimal growth transfers to each intermediate cutoff. The lower error budget is not rescaled. -/
theorem transfer (P : ℕ → Prop) (closed : ∀ x, P x → P (x/10))
    (n w v Y : ℕ) (hy : Y ≤ 10^(n+w)) :
    let A := fun x => ((Finset.range x).filter P).card
    2*(10^(w+v)*A (10^n)) < 2*A (10^(n+(w+v))) + A (10^n) →
    2*(10^v*A Y) < 2*A (Y*10^v) + A (10^n) := by
  intro A fast
  have h := lost_mono P closed hy v
  have g := lost_mono P closed (Nat.zero_le (10^n)) w
  simp only [zero_mul,Finset.range_zero,Finset.filter_empty,Finset.card_empty,
    zero_add,add_zero,←pow_add] at g
  change A (10^(n+w)) ≤ A (10^n)*10^w at g
  change A (10^(n+w)*10^v) + A Y*10^v ≤
    A (Y*10^v) + A (10^(n+w))*10^v at h
  have k := Nat.mul_le_mul_right (10^v) g
  rw [←Nat.add_assoc n w v,pow_add (10:ℕ) (n+w),pow_add,
    Nat.mul_comm (10^w*10^v),←Nat.mul_assoc (A (10^n)) (10^w) (10^v)] at fast
  rw [Nat.mul_comm (10^v)]
  omega

/-- Two steps losing half a parent each lose at least one complete
descendant in the resulting longer block. -/
theorem two_losses {D x y z c : ℕ} (hd : 2 ≤ D) (hc : c+1 = D*D)
    (a : 2*y+x ≤ 2*(D*x)) (b : 2*z+y ≤ 2*(D*y)) : z ≤ c*x := by
  have h := Nat.mul_le_mul_left D a
  rw [Nat.mul_add,Nat.mul_left_comm D 2,Nat.mul_left_comm D 2] at h
  have e := congrArg (fun t => t*x) hc
  rw [Nat.add_mul,one_mul,Nat.mul_assoc] at e
  have low := Nat.mul_le_mul_right x hd
  omega

/-- Actual values may differ from the dictionary by any fixed number of
early exceptions. A permanent failure of one growth window would imply
an exponential loss at twice its width. -/
theorem fast_windows (P Q : ℕ → Prop) (c : ℕ) :
    let A := fun X : ℕ => ((Finset.range X).filter P).card
    let H := fun X : ℕ => ((Finset.range X).filter Q).card
    (∀ X, H X ≤ A X+c) →
    (∀ k : ℕ, 0 < k → ∀ C : ℕ, ∃ r : ℕ, C*(10^k-1)^r < H (10^(k*r))) →
    ∀ k : ℕ, 0 < k → ∀ N, ∃ n ≥ N,
      2 * (10^k * A (10^n)) < 2 * A (10^(n+k)) + A (10^n) := by
  intro A H early growth k hk N
  by_contra! slow
  let b := 10^(k+k)-1
  have big : 2 ≤ 10^k := le_trans (by decide : 2 ≤ (10:ℕ)) (Nat.le_self_pow hk.ne' _)
  have bc : b+1 = 10^k*10^k := by
    unfold b
    rw [Nat.sub_add_cancel (by positivity : 0 < 10^(k+k)),pow_add]
  have bp : 0 < b := by have := Nat.mul_le_mul big big;omega
  have bound (r : ℕ) : A (10^(N+(k+k)*r)) ≤ b^r*A (10^N) := by
    induction r with
    | zero => simp
    | succ r ih =>
      let n := N+(k+k)*r
      have h := two_losses big bc (slow n (by unfold n;omega)) (slow (n+k) (by unfold n;omega))
      rw [Nat.mul_succ,←Nat.add_assoc,←Nat.add_assoc,pow_succ',Nat.mul_assoc]
      exact h.trans (Nat.mul_le_mul_left _ ih)
  obtain ⟨r,hr⟩ := growth (k+k) (by omega) (A (10^N)+c)
  have mono : A (10^((k+k)*r)) ≤ A (10^(N+(k+k)*r)) :=
    count_mono P (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _))
  apply hr.not_ge
  calc
    H (10^((k+k)*r)) ≤ A (10^((k+k)*r))+c := early _
    _ ≤ b^r*A (10^N)+c := Nat.add_le_add_right (mono.trans (bound r)) _
    _ ≤ b^r*A (10^N)+b^r*c := Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (by positivity)) _
    _ = (A (10^N)+c)*b^r := by ring

theorem large_counts (P Q : ℕ → Prop) (c : ℕ) :
    let A := fun X : ℕ => ((Finset.range X).filter P).card
    let H := fun X : ℕ => ((Finset.range X).filter Q).card
    (∀ X, H X ≤ A X+c) →
    (∀ k : ℕ, 0 < k → ∀ C : ℕ, ∃ r : ℕ, C*(10^k-1)^r < H (10^(k*r))) →
    ∀ R : ℕ, ∃ N : ℕ, ∀ X ≥ 10^N, R ≤ A X := by
  intro A H early growth R
  obtain ⟨r,hr⟩ := growth 1 (by decide) (R+c)
  refine ⟨1*r,fun X hx => le_trans ?_ (count_mono P hx)⟩
  have e := early (10^(1*r))
  have h : R+c ≤ (R+c)*(10^1-1)^r :=
    Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
  change R ≤ A (10^(1*r))
  omega

/-- Count the last digit 9 separately. Its parent is an attained
value or zero. If all parents are below T, only H T values are needed. -/
theorem last_column (P Q : ℕ → Prop) (closed : ∀ x, P x → P (x/10))
    (right : ∀ y, P (10*y+9) → y=0 ∨ Q y)
    (Z T : ℕ) (flat : ∀ y < Z, P y → y < T) :
    let A := fun X : ℕ => ((Finset.range X).filter P).card
    let H := fun X : ℕ => ((Finset.range X).filter Q).card
    A (Z*10) ≤ 9*A Z + (H T+1) := by
  intro A H
  let S := (Finset.range Z).filter P
  let U := (Finset.range T).filter Q
  have sub : (Finset.range (Z*10)).filter P ⊆
      (Finset.range 9 ×ˢ S).image (fun s => s.1+10*s.2) ∪
      (insert 0 U).image (fun y => 9+10*y) := by
    intro x hx
    obtain ⟨h,hp⟩ := Finset.mem_filter.mp hx
    have lt : x/10 < Z := (Nat.div_lt_iff_lt_mul (by decide : 0<10)).mpr (Finset.mem_range.mp h)
    have pref := closed x hp
    by_cases l : x%10 < 9
    · apply Finset.mem_union_left
      exact Finset.mem_image.mpr ⟨(x%10,x/10),Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr l,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr lt,pref⟩⟩,
        Nat.mod_add_div x _⟩
    apply Finset.mem_union_right
    have eq : 9+10*(x/10) = x := by omega
    refine Finset.mem_image.mpr ⟨x/10,?_,eq⟩
    rcases right (x/10) (by rw [Nat.add_comm,eq];exact hp) with z|q
    · exact Finset.mem_insert.mpr (Or.inl z)
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (flat _ lt pref),q⟩)
  have h := (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add Finset.card_image_le (Finset.card_image_le.trans (Finset.card_insert_le 0 U))))
  rw [Finset.card_product,Finset.card_range] at h
  exact h

/-- One decimal window and one observed dyadic comparison for H.
Only the early-exception bound and the accounting for the last column
connect the two counting functions. -/
theorem finite_test (P Q : ℕ → Prop) (c : ℕ)
    (closed : ∀ x, P x → P (x/10))
    (right : ∀ y, P (10*y+9) → y=0 ∨ Q y)
    (n w u v p j k : ℕ) (lt : 2^u < 10^v)
    (low : 10^n ≤ 2^j) (high : 2^j ≤ 10^(n+w))
    (lo : p*10^k ≤ 2^(j+u)) (hi : 2^j*10^v ≤ (p+1)*10^k) :
    let A := fun x => ((Finset.range x).filter P).card
    let H := fun x => ((Finset.range x).filter Q).card
    H (2^j) ≤ A (2^j)+c →
    (4*2^u+1)*c+4 ≤ A (2^j) →
    2*(10^(w+(v+1))*A (10^n)) < 2*A (10^(n+(w+(v+1)))) + A (10^n) →
    4*H (2^(j+u)) ≤ (4*2^u+1)*H (2^j) → P p := by
  intro A H early wide fast small
  by_contra hole
  have flat (x : ℕ) (hx : x < 2^j*10^v) (px : P x) : x < 2^(j+u) := by
    by_contra! h
    have L := (Nat.le_div_iff_mul_le (by positivity : 0 < 10^k)).mpr (lo.trans h)
    have R := (Nat.div_lt_iff_lt_mul (by positivity : 0 < 10^k)).mpr (hx.trans_le hi)
    have eq : x/10^k = p := by omega
    have he := discard closed px k
    rw [eq] at he
    exact hole he
  have col : A (2^j*10^v*10) ≤ 9*A (2^j*10^v) + (H (2^(j+u))+1) :=
    last_column P Q closed right _ _ flat
  have mx := lost_mono P closed (Nat.zero_le (2^j)) v
  simp only [zero_mul,Finset.range_zero,Finset.filter_empty,Finset.card_empty,
    zero_add,add_zero] at mx
  change A (2^j*10^v) ≤ A (2^j)*10^v at mx
  rw [Nat.mul_comm (A (2^j))] at mx
  have h : 2*(10^(v+1)*A (2^j)) < 2*A (2^j*10^(v+1)) + A (10^n) :=
    transfer P closed n w (v+1) (2^j) high fast
  have m : A (10^n) ≤ A (2^j) := count_mono P low
  have e := Nat.mul_le_mul_right (A (2^j)) (show 2^u+1 ≤ 10^v from lt)
  rw [Nat.add_mul,one_mul] at e
  have g := small.trans (Nat.mul_le_mul_left _ early)
  rw [Nat.mul_add (4*2^u+1),Nat.add_mul _ _ (A (2^j)),one_mul,Nat.mul_assoc 4] at g
  have eq : 2^j*10^(v+1) = 2^j*10^v*10 := by rw [pow_succ,Nat.mul_assoc]
  rw [eq,pow_succ',Nat.mul_assoc 10] at h
  omega

/-- General sufficient criterion for a division-closed dictionary P and
a set Q of attained values. The exponent j and decimal width n need
not correspond to the same absolute cutoff. -/
theorem all_positive (P Q : ℕ → Prop) (c : ℕ)
    (closed : ∀ x, P x → P (x/10))
    (right : ∀ y, P (10*y+9) → y=0 ∨ Q y) :
    let A := fun X : ℕ => ((Finset.range X).filter P).card
    let H := fun X : ℕ => ((Finset.range X).filter Q).card
    (∀ X, H X ≤ A X+c) →
    (∀ k : ℕ, 0 < k → ∀ C : ℕ, ∃ r : ℕ, C*(10^k-1)^r < H (10^(k*r))) →
    (∀ L : ℕ, ∃ J, ∀ j ≥ J, L*H (2^(j+1)) ≤ (2*L+1)*H (2^j)) →
    ∀ p, 0 < p → P p := by
  intro A H early growth upper p hp
  obtain ⟨u,v,_,lt,near⟩ := near_square p
  obtain ⟨w,grid⟩ := align p u v hp lt near
  obtain ⟨J,hJ⟩ := chain H upper u 4
  obtain ⟨N,hN⟩ := large_counts P Q c early growth ((4*2^u+1)*c+4)
  obtain ⟨n,hn,fast⟩ :=
    fast_windows P Q c early growth (w+(v+1)) (by omega) (J+N)
  obtain ⟨j,k,nj,low,high,lo,hi⟩ := grid n
  have wide := hN (2^j) ((Nat.pow_le_pow_right (by decide : 0<10) (show N≤n by omega)).trans low)
  exact finite_test P Q c closed right n w u v p j k lt low high lo hi
    (early _) wide fast (hJ j (by omega))

-- The next three lemmas are from @qxy2003, oeis-a301743.R1.

theorem prefix_extendible {a : ℕ → ℕ} (hex : ∃ f, Valid f) (ha : IsLexEarliest a)
    (n : ℕ) : ∃ f, Valid f ∧ ∀ i < n, f i = a i := by
  induction n with
  | zero =>
    obtain ⟨f, hf⟩ := hex
    exact ⟨f, hf, by omega⟩
  | succ n ih =>
    obtain ⟨g, hg, hag⟩ := ih
    let S : Set ℕ := {v | ∃ f, Valid f ∧ (∀ i < n, f i = a i) ∧ f n = v}
    have hS : S.Nonempty := ⟨g n, g, hg, hag, rfl⟩
    obtain ⟨f, hf, haf, hlast⟩ := Nat.sInf_mem hS
    refine ⟨f, hf, fun i hi => ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hj | rfl
    · exact haf i hj
    · exact hlast.trans (ha _).symm

theorem digitStr_congr {f g : ℕ → ℕ} {n : ℕ} (h : ∀ i < n, f i = g i) :
    digitStr f n = digitStr g n := by
  apply List.flatMap_congr
  intro i hi
  rw [h i (List.mem_range.mp hi)]

theorem valid_of_lex {a : ℕ → ℕ} (hex : ∃ f, Valid f) (ha : IsLexEarliest a) : Valid a := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    obtain ⟨f, hf, ha'⟩ := prefix_extendible hex ha (i+1)
    rw [← ha' i (by omega)]
    exact hf.1 i
  · intro i j h
    obtain ⟨f, hf, ha'⟩ := prefix_extendible hex ha (max i j + 1)
    apply hf.2.1
    rwa [ha' i (by omega), ha' j (by omega)]
  · intro n m
    obtain ⟨f, hf, ha'⟩ := prefix_extendible hex ha (max n (m+1))
    have hn : digitStr f n = digitStr a n := digitStr_congr fun i hi => ha' i (by omega)
    have hm : digitStr (fun i => f i + f (i+1)) m =
        digitStr (fun i => a i + a (i+1)) m :=
      digitStr_congr fun i hi => by rw [ha' i (by omega), ha' (i+1) (by omega)]
    rw [← hn, ← hm]
    exact hf.2.2 n m

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/385781
-- Adapted from the proof of main through the local ancestors lemma.
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
theorem guarded_cut {a : ℕ → ℕ} (ha : IsLexEarliest a) (hv : Valid a)
    {n m d : ℕ} {u : List ℕ} (h : 12 ≤ n) (hm : 0 < m) (hd : d ≠ 0)
    (he : (Nat.digits 10 (a n)).reverse = (Nat.digits 10 m).reverse ++ d :: u) :
    ∃ i < n, a i = m := by
  let digits (x : ℕ) := (Nat.digits 10 x).reverse
  let sums (a : ℕ → ℕ) (i : ℕ) := a i + a (i+1)
  have step (a : ℕ → ℕ) (n : ℕ) : digitStr a (n+1) = digitStr a n ++ digits (a n) := by
    simp [digitStr,digits,List.range_succ]
  have pref (a : ℕ → ℕ) {n m : ℕ} (h : n ≤ m) : digitStr a n <+: digitStr a m := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    clear h
    induction k with
    | zero => exact ⟨[], by simp⟩
    | succ k ih => exact ih.trans ⟨_,(step a (n+k)).symm⟩
  have agree {a f : ℕ → ℕ} {n : ℕ} (h : ∀ i<n, a i=f i) : digitStr a n = digitStr f n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [step,step f,ih (fun i hi => h i (by omega)),h n (by omega)]
  let fib (t r k : ℕ) :=
    (Nat.rec (motive := fun _ => ℕ × ℕ) (t,r) (fun _ z => (z.2,z.1+z.2)) k).1
  have fib_pos {t r : ℕ} (ht : 0<t) (hr : 0<r) (k : ℕ) : 0 < fib t r k := by
    induction k using Nat.twoStepInduction with
    | zero => exact ht
    | one => exact hr
    | more k ih _ => change 0 < fib t r k + _; omega

  have extend (a : ℕ → ℕ) (n r : ℕ) (pos : ∀ i≤n,0<a i)
      (inj : ∀ i≤n, ∀ j≤n, a i = a j → i=j)
      (fresh : ∀ i≤n, a i<r)
      (sync : digitStr (sums a) n = digitStr a (n+1) ++ digits r) :
      ∃ f : ℕ → ℕ, Valid f ∧ (∀ i≤n, f i = a i) ∧ f (n+1) = r := by
    let u := fib (a n) r
    let f (i : ℕ) := if i<n then a i else u (i-n)
    have after (k : ℕ) : f (n+k) = u k := by simp [f]
    have before (i : ℕ) (hi : i≤n) : f i=a i := by
      rcases lt_or_eq_of_le hi with h|rfl
      · simp [f,h]
      · simp [f,u,fib]
    have h0 := pos n le_rfl
    have hr : 0<r := lt_trans h0 (fresh n le_rfl)
    have up : StrictMono u := strictMono_nat_of_lt_succ (by
      intro k
      cases k with
      | zero => exact fresh n le_rfl
      | succ k => change u (k+1)<u k+u (k+1); have := fib_pos h0 hr k; dsimp [u] at *; omega)
    have beyond {i j : ℕ} (hi : i≤n) (hj : n<j) : f i<f j := by
      rw [before i hi, show j=n+(j-n) by omega,after]
      exact (fresh i hi).trans_le (up.monotone (show 1≤j-n by omega))
    have fi : Function.Injective f := by
      intro i j e
      by_cases hi : i≤n <;> by_cases hj : j≤n
      · exact inj i hi j hj ((before i hi).symm.trans (e.trans (before j hj)))
      · exact False.elim ((beyond hi (by omega)).ne e)
      · exact False.elim ((beyond hj (by omega)).ne e.symm)
      · have ee : u (i-n)=u (j-n) := by simpa [f,show ¬i<n by omega,show ¬j<n by omega] using e
        have := up.injective ee
        omega
    have fp (i : ℕ) : 0<f i := by
      by_cases h : i≤n
      · rw [before i h]; exact pos i h
      · simp only [f,if_neg (show ¬i<n by omega)]; exact fib_pos h0 hr _
    have align (k : ℕ) : digitStr (sums f) (n+k) = digitStr f (n+k+2) := by
      induction k with
      | zero =>
        rw [Nat.add_zero,step f (n+1),after]
        have left := agree (a := sums f) (f := sums a) (n:=n) (fun i h => by
          simp [sums,before i (by omega),before (i+1) (by omega)])
        rw [left,sync,agree (a:=f) (f:=a) (n:=n+1) (fun i h => before i (by omega))]
        rfl
      | succ k ih =>
        change digitStr (sums f) ((n+k)+1) = digitStr f ((n+k+2)+1)
        rw [step (sums f) (n+k),step f (n+k+2),ih]
        congr 2
        change f (n+k)+f (n+(k+1)) = f (n+(k+2))
        rw [after,after,after]
    refine ⟨f,⟨fp,fi,?_⟩,before,after 1⟩
    intro N M
    have h := pref (sums f) (show M ≤ n+(N+M) by omega)
    rw [align] at h
    exact List.prefix_or_prefix_of_prefix (pref f (show N ≤ n+(N+M)+2 by omega)) h

  let compat (A B : List ℕ) : Prop := A <+: B ∨ B <+: A
  have digits_start {v : ℕ} (hv : 0<v) : ∃ h t, digits v = h::t ∧ h≠0 := by
    have hne : (Nat.digits 10 v) ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hv.ne'
    have h := Nat.getLast_digit_ne_zero 10 hv.ne'
    rw [List.getLast_eq_head_reverse hne] at h
    change (digits v).head _ ≠ 0 at h
    have nz : digits v ≠ [] := fun eq => hne (List.reverse_eq_nil_iff.mp eq)
    exact ⟨(digits v).head nz,(digits v).tail,(List.cons_head_tail nz).symm,h⟩
  have cancel {A B P : List ℕ} : compat (P++A) (P++B) ↔ compat A B := by
    simp [compat]
  have mismatch {d e : ℕ} {x y : List ℕ} (hc : compat (d::x) (e::y)) : d=e := by
    rcases hc with ⟨t,h⟩|⟨t,h⟩ <;> simp_all
  have valid_cuts (f : ℕ → ℕ) (hf : Valid f) (n m : ℕ) :
      compat (digitStr f n) (digitStr (sums f) m) ∧
      (∀ t, digitStr (sums f) m ≠ digitStr f n ++ 0::t) ∧
      (∀ t, digitStr f n ≠ digitStr (sums f) m ++ 0::t) := by
    refine ⟨hf.2.2 n m,?_,?_⟩
    · intro t ht
      obtain ⟨h,r,hr,hn⟩ := digits_start (hf.1 n)
      have hc : compat (digitStr f (n+1)) (digitStr (sums f) m) := hf.2.2 _ _
      rw [step,ht,hr] at hc
      exact hn (mismatch (cancel.mp hc))
    · intro t ht
      have hpos : 0<sums f m := by dsimp [sums]; have := hf.1 m; omega
      obtain ⟨h,r,hr,hn⟩ := digits_start hpos
      have hc : compat (digitStr f n) (digitStr (sums f) (m+1)) := hf.2.2 _ _
      rw [step,ht,hr] at hc
      exact hn (mismatch (cancel.mp hc)).symm

  let put (a : ℕ → ℕ) (n m i : ℕ) := if i=n then m else a i
  have insert_at (a : ℕ → ℕ) (ha : Valid a) (n m r : ℕ)
      (hm : 0 < m) (miss : ∀ i<n, a i≠m)
      (large : ∀ i<n, a i<r) (hmr : m<r)
      (sync : digitStr (sums (put a n m)) n = digitStr (put a n m) (n+1) ++ digits r) :
      ∃ f : ℕ → ℕ, Valid f ∧ (∀ i<n, f i=a i) ∧ f n=m := by
    let b := put a n m
    have pre (i : ℕ) (h : i<n) : b i = a i := by simp [b,put,h.ne]
    have atn : b n=m := by simp [b,put]
    have pos (i : ℕ) (h : i≤n) : 0<b i := by
      rcases lt_or_eq_of_le h with h|rfl
      · rw [pre i h]; exact ha.1 i
      · rwa [atn]
    have fresh (i : ℕ) (h : i≤n) : b i<r := by
      rcases lt_or_eq_of_le h with h|rfl
      · rw [pre i h]; exact large i h
      · rwa [atn]
    have inj (i : ℕ) (hi : i≤n) (j : ℕ) (hj : j≤n) (e : b i=b j) : i=j := by
      rcases lt_or_eq_of_le hi with hi|rfl <;> rcases lt_or_eq_of_le hj with hj|rfl
      · exact ha.2.1 ((pre i hi).symm.trans (e.trans (pre j hj)))
      · exact False.elim (miss i hi ((pre i hi).symm.trans (e.trans atn)))
      · exact False.elim (miss j hj ((pre j hj).symm.trans (e.symm.trans atn)))
      · rfl
    obtain ⟨f,hf,hpre,_⟩ := extend b n r pos inj fresh sync
    exact ⟨f,hf,fun i hi => (hpre i hi.le).trans (pre i hi),(hpre n le_rfl).trans atn⟩

  -- Numeric dominance alone needs a tie condition on lengths.
  let safe (a : ℕ → ℕ) (n r : ℕ) : Prop :=
    digitStr (sums a) n = digitStr a (n+1) ++ digits r ∧
    (∀ i ≤ n, a i < r) ∧
    ((∀ i ≤ n, (digits (a i)).length < (digits r).length) ∨
      (digits (a n)).length = (digits r).length)

  let cut (r x : ℕ) : Prop :=
    ∃ u, digits r = digits x ++ u ∧ ∀ v, u ≠ 0::v

  have len_mono {x y : ℕ} (h : x ≤ y) : (digits x).length ≤ (digits y).length := by
    simp only [digits,List.length_reverse]
    rw [Nat.digits_length_le_iff (by decide : 1<10)]
    exact lt_of_le_of_lt h ((Nat.digits_length_le_iff (by decide : 1<10) y).mp le_rfl)

  have lt_by_len {x y : ℕ} (h : (digits x).length < (digits y).length) : x < y :=
    lt_of_not_ge (fun h' => h.not_ge (len_mono h'))

  have normal {u : List ℕ} (h : ∀ x ∈ u, x < 10) (h0 : ∀ v, u ≠ 0::v) :
      ∃ r, digits r = u := by
    refine ⟨Nat.ofDigits 10 u.reverse, ?_⟩
    unfold digits
    rw [Nat.digits_ofDigits 10 (by decide) _ (by simpa using h) ?_, List.reverse_reverse]
    intro hn
    rw [List.getLast_eq_head_reverse hn]
    cases u with
    | nil => simp at hn
    | cons x l =>
      have hx : x ≠ 0 := by rintro rfl; exact h0 l rfl
      simpa using hx

  have dig_bound (v : ℕ) : ∀ d ∈ digits v, d < 10 := by
    intro d hd
    exact Nat.digits_lt_base (by decide : 1 < 10) (by simpa [digits] using hd : d ∈ Nat.digits 10 v)

  -- A proper cut either preserves a strict length gap or creates one.
  have transition {a : ℕ → ℕ} {n r x : ℕ} (hs : safe a n r) (hp : 0 < a n)
      (hx : 0 < x) (hc : cut r x) :
      ∃ s, (∀ i ≤ n, a i < s) ∧ x < s ∧
      (((∀ i ≤ n, (digits (a i)).length < (digits s).length) ∧
         (digits x).length < (digits s).length) ∨ (digits x).length = (digits s).length) ∧
      digitStr (sums a) n ++ digits (a n + x) =
        digitStr a (n+1) ++ digits x ++ digits s := by
    obtain ⟨hs,hi,hl⟩ := hs
    obtain ⟨u,hu,hn⟩ := hc
    have hy := len_mono (Nat.le_add_left x (a n))
    have hz := len_mono (Nat.le_add_right (a n) x)
    cases u with
    | nil =>
      have hr : r = x := Nat.digits_inj_iff.mp (List.reverse_injective (by simpa [digits] using hu : (Nat.digits 10 r).reverse = (Nat.digits 10 x).reverse))
      subst x
      refine ⟨a n + r, fun i h => (hi i h).trans_le (Nat.le_add_left _ _), by omega, ?_, by rw [hs]⟩
      rcases hy.eq_or_lt with h|h
      · exact Or.inr h
      · exact Or.inl ⟨fun i h' => lt_of_le_of_lt (len_mono (hi i h').le) h,h⟩
    | cons d v =>
      obtain ⟨s,he⟩ := normal (u := (d::v) ++ digits (a n+x)) (by
        intro b hb
        rcases List.mem_append.mp hb with h|h
        · apply dig_bound r b; rw [hu]; exact List.mem_append_right _ h
        · exact dig_bound _ b h) (by
          intro w hw
          have hd := (List.cons.inj hw).1
          exact hn v (by rw [hd]))
      have h1 := congrArg List.length hu
      have h2 := congrArg List.length he
      simp only [List.length_append,List.length_cons] at h1 h2
      have hshort (i : ℕ) (h : i ≤ n) : (digits (a i)).length < (digits s).length := by
        rcases hl with l|l
        · have := l i h; omega
        · have := len_mono (hi i h).le; omega
      have hxs : (digits x).length < (digits s).length := by omega
      refine ⟨s,fun i h => lt_by_len (hshort i h),lt_by_len hxs,Or.inl ⟨hshort,hxs⟩,?_⟩
      rw [hs,hu,he]
      simp only [List.append_assoc]

  have insert_cut {a : ℕ → ℕ} {n r x : ℕ} (hv : Valid a) (hs : safe a n r)
      (hx : 0 < x) (miss : ∀ i ≤ n, a i ≠ x) (hc : cut r x) :
      ∃ f : ℕ → ℕ, Valid f ∧ (∀ i < n+1, f i = a i) ∧ f (n+1) = x := by
    obtain ⟨s,hlt,hx',_,he⟩ := transition hs (hv.1 n) hx hc
    apply insert_at a hv (n+1) x s hx (fun i h => miss i (by omega)) (fun i h => hlt i (by omega)) hx'
    have hp (i : ℕ) (h : i ≤ n) : put a (n+1) x i = a i := by
      simp [put,show i ≠ n+1 by omega]
    have hq : put a (n+1) x (n+1) = x := by simp [put]
    have l : digitStr (sums (put a (n+1) x)) n = digitStr (sums a) n :=
      agree (fun i h => by simp [sums,hp i (by omega),hp (i+1) (by omega)])
    have m : digitStr (put a (n+1) x) (n+1) = digitStr a (n+1) :=
      agree (fun i h => hp i (by omega))
    rw [step (sums _) n,step (put _ _ _) (n+1),l,m,hq,show sums (put a (n+1) x) n = a n + x by
      simp only [sums,hp n le_rfl,hq]]
    exact he

  have lex_bound {a : ℕ → ℕ} {n r x : ℕ} (ha : IsLexEarliest a) (hv : Valid a)
      (hs : safe a n r) (hx : 0 < x) (miss : ∀ i ≤ n, a i ≠ x) (hc : cut r x) :
      a (n+1) ≤ x := by
    obtain ⟨f,hf,he,hx'⟩ := insert_cut hv hs hx miss hc
    rw [ha (n+1)]
    exact Nat.sInf_le ⟨f,hf,he,hx'⟩

  have actual_cut {a : ℕ → ℕ} {n r : ℕ} (ha : IsLexEarliest a) (hv : Valid a)
      (hs : safe a n r) : cut r (a (n+1)) := by
    have hle : a (n+1) ≤ r := lex_bound ha hv hs ((hv.1 n).trans (hs.2.1 n le_rfl))
      (fun i h => (hs.2.1 i h).ne) ⟨[],by simp,by simp⟩
    have hlen := len_mono hle
    obtain ⟨hc,h0,_⟩ := valid_cuts a hv (n+1+1) n
    rw [step a (n+1),hs.1] at hc h0
    have hpre : digits (a (n+1)) <+: digits r := by
      rcases cancel.mp hc with h|⟨u,hu⟩
      · exact h
      · have ht := congrArg List.length hu
        rw [List.length_append] at ht
        have nil : u = [] := List.length_eq_zero_iff.mp (by omega)
        rw [nil,List.append_nil] at hu
        rw [hu]
    obtain ⟨u,hu⟩ := hpre
    refine ⟨u,hu.symm,fun v he => h0 v ?_⟩
    rw [← hu,he,List.append_assoc]

  have advance {a : ℕ → ℕ} {n r : ℕ} (ha : IsLexEarliest a) (hv : Valid a)
      (hs : safe a n r) : ∃ s, safe a (n+1) s := by
    obtain ⟨s,hlt,hx,hl,he⟩ := transition hs (hv.1 n) (hv.1 _) (actual_cut ha hv hs)
    refine ⟨s,?_,?_,?_⟩
    · rw [step (sums a) n,step a (n+1)]
      exact he
    · intro i hi
      rcases lt_or_eq_of_le hi with h|rfl
      · exact hlt i (by omega)
      · exact hx
    · rcases hl with ⟨hl,hl'⟩|h
      · left
        intro i hi
        rcases lt_or_eq_of_le hi with h|rfl
        · exact hl i (by omega)
        · exact hl'
      · exact Or.inr h

  -- Check the seed with the kernel, including all smaller positive candidates.
  let seed (i : ℕ) := [1,109,878,8,6,14,20,3,4,2,37,63][i]?.getD 0

  have seed_extend : ∃ f, Valid f ∧ ∀ i ≤ 11, f i = seed i := by
    have pos : ∀ i : Fin 12, 0 < seed i := by decide
    have inj : ∀ i j : Fin 12, seed i = seed j → i = j := by decide
    have gt : ∀ i : Fin 12, seed i < 9100 := by decide
    have sync : digitStr (sums seed) 11 = digitStr seed 12 ++ digits 9100 := by decide
    obtain ⟨f,hf,hpre,_⟩ := extend seed 11 9100 (fun i hi => pos ⟨i,by omega⟩)
      (fun i hi j hj e => congrArg Fin.val (inj ⟨i,by omega⟩ ⟨j,by omega⟩ e))
      (fun i hi => gt ⟨i,by omega⟩) sync
    exact ⟨f,hf,hpre⟩

  let fits (U V : List ℕ) : Bool :=
    (U.isPrefixOf V && (V.drop U.length).head? != some 0) ||
    (V.isPrefixOf U && (U.drop V.length).head? != some 0)

  have fits_ok (a : ℕ → ℕ) (hv : Valid a) (n m : ℕ) :
      fits (digitStr a n) (digitStr (sums a) m) = true := by
    obtain ⟨hc,h0,h1⟩ := valid_cuts a hv n m
    unfold fits
    rw [Bool.or_eq_true]
    rcases hc with ⟨t,ht⟩|⟨t,ht⟩
    · left
      rw [←ht]
      cases t with
      | nil => simp
      | cons d u =>
        have hd : d ≠ 0 := by rintro rfl; exact h0 u ht.symm
        simp [hd]
    · right
      rw [←ht]
      cases t with
      | nil => simp
      | cons d u =>
        have hd : d ≠ 0 := by rintro rfl; exact h1 u ht.symm
        simp [hd]

  let allowed (n x : ℕ) : Bool :=
    fits (digitStr (put seed n x) (n+1)) (digitStr (sums (put seed n x)) n)

  have rejected : ∀ n : Fin 12, ∀ x : Fin (seed n), 0 < (x : ℕ) →
      allowed n x = true → ∃ i : Fin n, seed i = x := by decide +kernel

  have initial {a : ℕ → ℕ} (ha : IsLexEarliest a) (hv : Valid a) :
      ∀ i ≤ 11, a i = seed i := by
    obtain ⟨f,hf,hpre⟩ := seed_extend
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      have high : a n ≤ seed n := by
        rw [ha n]
        exact Nat.sInf_le ⟨f,hf,fun i h => (hpre i (by omega)).trans (ih i h (by omega)).symm,hpre n hn⟩
      by_contra hne
      have low := high.lt_of_ne hne
      have he (i : ℕ) (h : i ≤ n) : put seed n (a n) i = a i := by
        rcases lt_or_eq_of_le h with h'|rfl
        · simp [put,h'.ne,ih i h' (by omega)]
        · simp [put]
      have he' : allowed n (a n) = true := by
        unfold allowed
        have hp : digitStr (put seed n (a n)) (n+1) = digitStr a (n+1) := agree (fun i h => he i (by omega))
        have hq : digitStr (sums (put seed n (a n))) n = digitStr (sums a) n := agree
          (fun i h => by simp only [sums,he i (by omega),he (i+1) (by omega)])
        rw [hp,hq]
        exact fits_ok a hv _ _
      obtain ⟨i,hi⟩ := rejected ⟨n,by omega⟩ ⟨a n,low⟩ (hv.1 n) he'
      have ilt : i.val < n := i.isLt
      have eq := hv.2.1 ((ih i.val ilt (by omega)).trans hi)
      omega

  have first_safe {a : ℕ → ℕ} (ha : IsLexEarliest a) (hv : Valid a) : safe a 11 9100 := by
    have h := initial ha hv
    have sh : digitStr (sums a) 11 = digitStr (sums seed) 11 :=
      agree (fun i hi => by simp only [sums,h i (by omega),h (i+1) (by omega)])
    have th : digitStr a 12 = digitStr seed 12 := agree (fun i hi => h i (by omega))
    have hh : ∀ i : Fin 12, (digits (seed i)).length < (digits 9100).length := by decide
    have ht (i : ℕ) (hi : i ≤ 11) : (digits (a i)).length < (digits 9100).length := by
      rw [h i hi]; exact hh ⟨i,by omega⟩
    refine ⟨?_,fun i hi => lt_by_len (ht i hi),Or.inl ht⟩
    rw [sh,th]
    decide

  have safe_forever {a : ℕ → ℕ} (ha : IsLexEarliest a) (hv : Valid a) (n : ℕ)
      (hn : 11 ≤ n) : ∃ r, safe a n r := by
    induction n, hn using Nat.le_induction with
    | base => exact ⟨9100,first_safe ha hv⟩
    | succ n hn ih =>
      obtain ⟨r,hr⟩ := ih
      exact advance ha hv hr

  have queue_rule {a : ℕ → ℕ} (ha : IsLexEarliest a) (hv : Valid a)
      (n : ℕ) (h : 11 ≤ n) :
      ∃ r, safe a n r ∧ cut r (a (n+1)) ∧
      ∀ x, 0 < x → cut r x → (∀ i ≤ n, a i ≠ x) →
        a (n+1) ≤ x ∧ ∃ f : ℕ → ℕ, Valid f ∧ (∀ i < n+1, f i = a i) ∧ f (n+1) = x := by
    obtain ⟨r,hr⟩ := safe_forever ha hv n h
    exact ⟨r,hr,actual_cut ha hv hr,fun x hx hc hm =>
      ⟨lex_bound ha hv hr hx hm hc, insert_cut hv hr hx hm hc⟩⟩

  change digits (a n) = digits m ++ d :: u at he
  cases n with
  | zero => omega
  | succ n =>
      obtain ⟨r,hs,⟨w,hw,_⟩,hl⟩ := queue_rule ha hv n (by omega)
      have hc : cut r m := by
        refine ⟨d :: (u ++ w),?_,by simp [hd]⟩
        rw [hw,he,List.append_assoc,List.cons_append]
      by_contra hno
      have hb := (hl m hm hc (fun i hi h' => hno ⟨i,by omega,h'⟩)).1
      have ht := len_mono hb
      rw [he,List.length_append,List.length_cons] at ht
      omega

/-- The count bound rules out the degenerate empty-infimum case. -/
theorem valid_here {a : ℕ → ℕ} (ha : IsLexEarliest a) (growth : H1) : Valid a := by
  apply valid_of_lex _ ha
  by_contra no
  have az (i : ℕ) : a i = 0 := by
    have empty : {v : ℕ | ∃ f : ℕ → ℕ, Valid f ∧ (∀ j < i, f j = a j) ∧ f i = v} = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro v ⟨f,hf,_⟩
      exact no ⟨f,hf⟩
    rw [ha i,empty,Nat.sInf_empty]
  obtain ⟨r,hr⟩ := growth a ha 1 (by decide) 1
  have sub : ((Finset.range (10^(1*r))).filter (fun x => ∃ i, a i=x)) ⊆ {0} := by
    intro x hx
    obtain ⟨_,i,eq⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_singleton.mpr (eq.symm.trans (az i))
  have h := Finset.card_le_card sub
  rw [Finset.card_singleton] at h
  have lb : 1 ≤ 1*(10^1-1)^r := by rw [one_mul];exact Nat.pow_pos (by decide)
  exact hr.not_ge (h.trans lb)

/-- The two scalar conditions also expose the exact normalized decimal
word of every positive number, at an actual post-seed term boundary. -/
theorem prefixes {a : ℕ → ℕ} (ha : IsLexEarliest a) (growth : H1) (upper : H2)
    {p : ℕ} (hp : 0 < p) :
    ∃ i ≥ 12, (Nat.digits 10 p).reverse <+: (Nat.digits 10 (a i)).reverse := by
  let P := fun x : ℕ => ∃ i ≥ 12, (Nat.digits 10 x).reverse <+: (Nat.digits 10 (a i)).reverse
  let Q := fun x : ℕ => ∃ i, a i=x
  have hv := valid_here ha growth
  have closed (x : ℕ) (hx : P x) : P (x/10) := by
    by_cases zero : x = 0
    · simpa [zero] using hx
    obtain ⟨i,hi,w⟩ := hx
    have hd : Nat.digits 10 x = x%10 :: Nat.digits 10 (x/10) := by
      have e := Nat.digits_add 10 (by decide) (x%10) (x/10) (by omega) (by omega)
      rwa [Nat.mod_add_div] at e
    rw [hd,List.reverse_cons] at w
    exact ⟨i,hi,(List.prefix_append _ _).trans w⟩
  have early (X : ℕ) : ((Finset.range X).filter Q).card ≤ ((Finset.range X).filter P).card + 12 := by
    have sub : (Finset.range X).filter Q ⊆ (Finset.range X).filter P ∪
        (Finset.range 12).image a := by
      intro x hx
      obtain ⟨h,i,e⟩ := Finset.mem_filter.mp hx
      rcases lt_or_ge i 12 with lo|hi
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr lo,e⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h,i,hi,by rw [e]⟩)
    exact (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left (Finset.card_image_le.trans (Finset.card_range _).le) _))
  have right (y : ℕ) (hy : P (10*y+9)) : y=0 ∨ Q y := by
    rcases Nat.eq_zero_or_pos y with z|pos
    · exact Or.inl z
    obtain ⟨i,hi,w,he⟩ := hy
    rw [Nat.add_comm (10*y), Nat.digits_add 10 (by decide) 9 y (by decide)
      (Or.inl (by decide)),List.reverse_cons,List.append_assoc] at he
    obtain ⟨j,_,e⟩ := guarded_cut ha hv hi pos (d:=9) (by decide) (u:=w) he.symm
    exact Or.inr ⟨j,e⟩
  exact all_positive P Q 12 closed right early (growth a ha) (upper a ha) p hp

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a301743.main := by
  intro growth upper a ha
  have hv := valid_here ha growth
  refine ⟨hv.2.1,hv.1,?_⟩
  intro m hm
  obtain ⟨i,hi,w,he⟩ := prefixes ha growth upper (show 0 < 10*m+1 by omega)
  rw [Nat.add_comm (10*m), Nat.digits_add 10 (by decide) 1 m (by decide)
    (Or.inl (by decide)),List.reverse_cons,List.append_assoc] at he
  obtain ⟨j,_,e⟩ := guarded_cut ha hv hi hm (d:=1) (by decide) (u:=w) he.symm
  exact ⟨j,e⟩

end OMA.R_oeis_a301743_R2
