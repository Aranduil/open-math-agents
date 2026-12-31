import OMAReductions.R_bb6_two_unused_counter_R1

-- Reduction bb6-two-unused-counter.R1.H1.R1 of step bb6-two-unused-counter.R1.H1
-- Credit: @minimumnz

namespace OMA.R_bb6_two_unused_counter_R1_H1_R1

/-!
# Protecting a pair of bits in the five-cell counter

This is a sufficient arithmetic criterion, not an unconditional nonhalting
claim. It has no hypothesis about a halting offset, the existence of the next
reset or the existence of an even set bit. Both proposed bounds concern only
previously completed resets in a relation on five natural numbers.

Origin of the counter and shifted reset arithmetic: @yaosio,
https://github.com/yaosio/open-math-agents/tree/cs-open-research/research/cs/bb6-two-unused-counter
The exact gap map comes from the parent reduction by @MattGaiser.
The sibling GapRoom argument inspired the carry decomposition below.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/009e047ce169759d48afe90db47e73e2d51f3fdf/proofs/bb6-two-unused-counter.R1.H2.lean#L15-L24 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/009e047ce169759d48afe90db47e73e2d51f3fdf/proofs/bb6-two-unused-counter.R1.H2.lean#L391-L396 (via LTS Wiki)

The new point is the *quantitative* survival argument. A completed reset
uses 2u+1 bits and appends a marker at distance 7u+4 from the previous one.
H1 controls the maximum correction to the remaining high digits. H2 keeps
two markers of opposite parity above the region affected by corrections.
Borrowing is allowed: if the selected even bit is lost to a borrow, a bit
two places below it is present. See nearEven, pairStep and counterInvariant.
The second half then implements the whole simulation in the exact gap map,
including the atypical initial flag and short double slides.
-/

-- A state records the right word length k at the last overflow, the remaining
-- left integer N, half the number of consumed bits h, a right correction r,
-- and the separation d of two high markers. Each edge consumes one set bit.
-- An even zero count j ends a reset. An odd one continues the same reset.
-- Only completed resets occur in the two inequalities below.
--
-- Individual reset size. A reset consuming 2u+1 bits requires 16u+12 ≤ k.
def H1 : Prop :=
  let edge := fun x y : ℕ × ℕ × ℕ × ℕ × ℕ =>
    ∃ k j q h r d : ℕ, x = (k,2^j*(2*q+1),h,r,d) ∧
      let u := h + (j+1)/2
      let v := (4*r+4*2^j-1)*2^((5*j+j%2)/2)
      let l := k+5*u+3
      let s := (if u%2=1 then 0 else d)+7*u+4
      y = if j%2=0 then (l,2^(l-1)+q-v,0,0,s) else (k,q,u,v,d)
  let reach := Relation.ReflTransGen edge (32,2281639315,0,0,5)
  ∀ k j q h r d : ℕ, reach (k,2^j*(2*q+1),h,r,d) →
    j%2 = 0 → 16*(h+(j+1)/2)+12 ≤ k

-- Spacing of odd values of u. Each even u adds 7u+4 to the spacing.
-- Each odd u replaces the spacing by 7u+4.
def H2 : Prop :=
  let edge := fun x y : ℕ × ℕ × ℕ × ℕ × ℕ =>
    ∃ k j q h r d : ℕ, x = (k,2^j*(2*q+1),h,r,d) ∧
      let u := h + (j+1)/2
      let v := (4*r+4*2^j-1)*2^((5*j+j%2)/2)
      let l := k+5*u+3
      let s := (if u%2=1 then 0 else d)+7*u+4
      y = if j%2=0 then (l,2^(l-1)+q-v,0,0,s) else (k,q,u,v,d)
  let reach := Relation.ReflTransGen edge (32,2281639315,0,0,5)
  ∀ k n d : ℕ, reach (k,n,0,0,d) → k/3+d < k

-- A protected marker can be slightly below the odd multiple of 2^e.
-- If the marker borrowed, the bit TWO places below it is still set.
theorem nearEven {k n e : ℕ} (hk : 32 ≤ k) (he : k/3 ≤ e) (p : e%2 = 0)
    (g : ∃ m : ℕ, 2^e*(2*m+1) ≤ n + 2^(k/3-2) ∧ n < 2^e*(2*m+2)) :
    ∃ i m : ℕ, i%2 = 0 ∧ 2^i*(2*m+1) ≤ n ∧ n < 2^i*(2*m+2) := by
  obtain ⟨m,a,b⟩ := g
  by_cases ht : 2^e*(2*m+1) ≤ n
  · exact ⟨e,m,p,ht,b⟩
  have hs : 2^(k/3-2) ≤ (2:ℕ)^(e-2) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have eq : (2:ℕ)^e = 2^(e-2)*4 := by
    calc
      _ = 2^(e-2+2) := by rw [Nat.sub_add_cancel (show 2 ≤ e by omega)]
      _ = _ := pow_add 2 _ 2
  have id : 2^e*(2*m+1) = 2^(e-2)*(2*(4*m+1)+2) := by rw [eq]; ring
  rw [id] at a ht
  refine ⟨e-2,4*m+1,by omega,?_,by omega⟩
  have v : 2^(e-2)*(2*(4*m+1)+1) + 2^(e-2) = 2^(e-2)*(2*(4*m+1)+2) := by ring
  omega

theorem bitContinues {j q : ℕ} (odd : j%2 ≠ 0)
    (g : ∃ i m : ℕ, i%2 = 0 ∧ 2^i*(2*m+1) ≤ 2^j*(2*q+1) ∧
      2^j*(2*q+1) < 2^i*(2*m+2)) :
    ∃ i m : ℕ, i%2 = 0 ∧ 2^i*(2*m+1) ≤ q ∧ q < 2^i*(2*m+2) := by
  obtain ⟨i,m,h,a,b⟩ := g
  have hi : j < i := by
    by_contra! bad
    have eq : (2:ℕ)^j = 2^i*(2*2^(j-i-1)) := by
      rw [← pow_succ',← pow_add,show i+(j-i-1+1)=j by omega]
    rw [eq,mul_assoc] at a b
    have lo := Nat.le_of_mul_le_mul_left a (by positivity)
    have up := (Nat.mul_lt_mul_left (by positivity : 0 < (2:ℕ)^i)).mp b
    rw [mul_assoc] at lo up
    omega
  let t := i-(j+1)
  have eq : (2:ℕ)^i = 2^j*(2*2^t) := by
    rw [← pow_succ',← pow_add,show j+(t+1)=i by unfold t; omega]
  rw [eq,mul_assoc] at a b
  have lo := Nat.le_of_mul_le_mul_left a (by positivity)
  have up := (Nat.mul_lt_mul_left (by positivity : 0 < (2:ℕ)^j)).mp b
  rw [mul_assoc] at lo up
  exact ⟨t,m,by unfold t; omega,by omega,by omega⟩

theorem topOrOther {k n d : ℕ} (hk : 32 ≤ k) (p : d%2 = 1) (s : k/3+d < k)
    (top : ∃ m : ℕ, 2^(k-1)*(2*m+1) ≤ n + 2^(k/3-2) ∧ n < 2^(k-1)*(2*m+2))
    (low : ∃ m : ℕ, 2^(k-1-d)*(2*m+1) ≤ n + 2^(k/3-2) ∧ n < 2^(k-1-d)*(2*m+2)) :
    ∃ i m : ℕ, i%2 = 0 ∧ 2^i*(2*m+1) ≤ n ∧ n < 2^i*(2*m+2) := by
  by_cases h : (k-1)%2 = 0
  · exact nearEven hk (by omega) h top
  exact nearEven hk (by omega) (by omega) low

-- The full correction exponent is at most 7u+2, the running one at most 7u.
theorem residual {r h : ℕ} (j : ℕ) (hr : r < 2^(7*h)) :
    (4*r+4*2^j-1)*2^((5*j+j%2)/2) < 2^(7*(h+(j+1)/2)+(if j%2=0 then 2 else 0)) := by
  have z : 0 < 2^j := by positivity
  have a : 4*r+4*2^j-1 < 2^(7*h)*2^j*2^2 := by
    nlinarith [Nat.mul_le_mul_right (2^j) (show r+1 ≤ 2^(7*h) from hr),
      Nat.le_mul_of_pos_right r z, Nat.sub_add_cancel (show 1 ≤ 4*r+4*2^j by omega)]
  have b := Nat.mul_lt_mul_of_pos_right a (by positivity : 0 < (2:ℕ)^((5*j+j%2)/2))
  rw [← pow_add,← pow_add,← pow_add] at b
  apply b.trans_le
  apply Nat.pow_le_pow_right (by decide)
  split <;> omega

theorem dropBlock {n h j q : ℕ} (a : 2^(2*h)*(2^j*(2*q+1)) ≤ n)
    (b : n < 2^(2*h)*(2^j*(2*q+1)+1)) :
    2^(2*h+j+1)*q ≤ n ∧ n < 2^(2*h+j+1)*(q+1) := by
  have z : 1 ≤ 2^j := show 0 < 2^j by positivity
  rw [pow_succ,pow_add]
  have g := Nat.mul_le_mul_left (2^(2*h)) z
  constructor <;> nlinarith

-- Cutting c low bits and adding a larger power transports a protected bit.
-- The subtraction v consumes at most half of the new error allowance.
theorem transport {b e c q v f u w : ℕ}
    (haul : 2^c*q ≤ b ∧ b < 2^c*(q+1)) (ec : c ≤ e) (fu : e-c < f)
    (budget : u + v ≤ w)
    (a : ∃ m : ℕ, 2^e*(2*m+1) ≤ b+u ∧ b < 2^e*(2*m+2)) :
    ∃ m : ℕ, 2^(e-c)*(2*m+1) ≤ (2^f+q-v)+w ∧ 2^f+q-v < 2^(e-c)*(2*m+2) := by
  obtain ⟨m,l,r⟩ := a
  have ep : (2:ℕ)^e = 2^c*2^(e-c) := by rw [← pow_add,Nat.add_sub_of_le ec]
  rw [ep,mul_assoc] at l r
  have r' := (Nat.mul_lt_mul_left (by positivity : 0 < (2:ℕ)^c)).mp
    (haul.1.trans_lt r)
  have l' : 2^(e-c)*(2*m+1) ≤ q+u := by
    by_contra! bad
    have L := Nat.mul_le_mul_left (2^c) (show q+u+1 ≤ 2^(e-c)*(2*m+1) from bad)
    have u' := Nat.le_mul_of_pos_left u (by positivity : 0 < (2:ℕ)^c)
    nlinarith [haul.2]
  let t := f-(e-c)-1
  have p : (2:ℕ)^f = 2^(e-c)*(2*2^t) := by
    rw [← pow_succ',← pow_add,show e-c+(t+1)=f by unfold t; omega]
  have id (i : ℕ) : 2^(e-c)*(2*(2^t+m)+i) = 2^f+2^(e-c)*(2*m+i) := by
    rw [p]; ring
  refine ⟨2^t+m,?_,?_⟩ <;> rw [id] <;> omega

theorem freshMarker {b k c q v l : ℕ} (hk : 32 ≤ k) (kl : k+3 ≤ l)
    (hb : b < 2^k) (haul : 2^c*q ≤ b ∧ b < 2^c*(q+1))
    (budget : 2^(k/3-2)+v ≤ 2^(l/3-2)) :
    2^(l-1) ≤ 2^(l-1)+q-v+2^(l/3-2) ∧ 2^(l-1)+q-v < 2^l := by
  have ql := (Nat.le_mul_of_pos_left q (by positivity : 0 < (2:ℕ)^c)).trans haul.1
  have bg : 2^k ≤ (2:ℕ)^(l-1) := Nat.pow_le_pow_right (by decide) (by omega)
  have ge : (2:ℕ)^l = 2^(l-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel (show 1 ≤ l by omega)]
  constructor
  · have aux (x y z w : ℕ) (h : z ≤ w) : x ≤ x+y-z+w := by omega
    exact aux _ _ _ _ ((Nat.le_add_left _ _).trans budget)
  · rw [ge,mul_two]
    exact (Nat.sub_le _ _).trans_lt (Nat.add_lt_add_left (ql.trans_lt (hb.trans_le bg)) _)

-- Reset the marker pair. For odd u use the previous high bit, otherwise
-- use the previously protected lower marker. Their separations are odd.
theorem pairStep {k b d u v q : ℕ}
    (hk : 32 ≤ k) (p : d%2 = 1)
    (top : 2^(k-1) ≤ b+2^(k/3-2)) (hb : b < 2^k)
    (low : ∃ m : ℕ, 2^(k-1-d)*(2*m+1) ≤ b+2^(k/3-2) ∧ b < 2^(k-1-d)*(2*m+2))
    (haul : 2^(2*u+1)*q ≤ b ∧ b < 2^(2*u+1)*(q+1))
    (vr : v < 2^(7*u+2)) (one : 16*u+12 ≤ k)
    {l s : ℕ} (lk : l = k+5*u+3) (ds : s = (if u%2=1 then 0 else d)+7*u+4)
    (many : l/3+s < l) :
    let n := 2^(l-1)+q-v
    s%2 = 1 ∧ 2^(l-1) ≤ n+2^(l/3-2) ∧ n < 2^l ∧
      (∃ m : ℕ, 2^(l-1-s)*(2*m+1) ≤ n+2^(l/3-2) ∧ n < 2^(l-1-s)*(2*m+2)) ∧
      (∃ i m : ℕ, i%2 = 0 ∧ 2^i*(2*m+1) ≤ n ∧ n < 2^i*(2*m+2)) := by
  have budget : 2^(k/3-2)+v ≤ 2^(l/3-2) := by
    have a : 2^(k/3-2) ≤ (2:ℕ)^(l/3-3) := Nat.pow_le_pow_right (by decide) (by omega)
    have c : 2^(7*u+2) ≤ (2:ℕ)^(l/3-3) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [show l/3-2 = l/3-3+1 by omega,pow_succ]
    omega
  have old : ∃ m : ℕ, 2^(k-1)*(2*m+1) ≤ b+2^(k/3-2) ∧ b < 2^(k-1)*(2*m+2) := by
    refine ⟨0,by simpa using top,?_⟩
    simpa only [mul_zero,zero_add,← pow_succ,Nat.sub_add_cancel (show 1 ≤ k by omega)] using hb
  have fresh := freshMarker hk (show k+3 ≤ l by omega) hb haul budget
  let n := 2^(l-1)+q-v
  have sep : s%2 = 1 := by split at ds <;> omega
  have g : ∃ m : ℕ, 2^(l-1-s)*(2*m+1) ≤ n+2^(l/3-2) ∧ n < 2^(l-1-s)*(2*m+2) := by
    split at ds
    · rw [show l-1-s = k-1-(2*u+1) by omega]
      exact transport (f:=l-1) haul (by omega) (by omega) budget old
    · rw [show l-1-s = k-1-d-(2*u+1) by omega]
      exact transport (f:=l-1) haul (by omega) (by omega) budget low
  refine ⟨sep,fresh.1,fresh.2,g,topOrOther (by omega) sep many ?_ g⟩
  refine ⟨0,by simpa using fresh.1,?_⟩
  simpa only [mul_zero,zero_add,← pow_succ,Nat.sub_add_cancel (show 1 ≤ l by omega)] using fresh.2

-- Eliminate the marker bookkeeping. The conclusion is a numerical
-- invariant closed under reading one set bit. Its left integer never vanishes.
set_option maxHeartbeats 1800000 in
theorem counterInvariant (small : H1) (frequent : H2) :
    ∃ A : ℕ → ℕ → ℕ → ℕ → Prop, A 32 2281639315 0 0 ∧
      (∀ k n h r, A k n h r → 0 < n) ∧
      ∀ k j q h r, A k (2^j*(2*q+1)) h r →
        let u := h + (j+1)/2
        let v := (4*r+4*2^j-1)*2^((5*j+j%2)/2)
        let l := k+5*u+3
        if j%2=0 then A l (2^(l-1)+q-v) 0 0 else A k q u v := by
  let edge := fun x y : ℕ × ℕ × ℕ × ℕ × ℕ =>
    ∃ k j q h r d : ℕ, x = (k,2^j*(2*q+1),h,r,d) ∧
      let u := h + (j+1)/2
      let v := (4*r+4*2^j-1)*2^((5*j+j%2)/2)
      let l := k+5*u+3
      let s := (if u%2=1 then 0 else d)+7*u+4
      y = if j%2=0 then (l,2^(l-1)+q-v,0,0,s) else (k,q,u,v,d)
  let reach := Relation.ReflTransGen edge (32,2281639315,0,0,5)
  let A := fun (k n h r : ℕ) =>
    32 ≤ k ∧ r < 2^(7*h) ∧
    (∃ i m : ℕ, i%2 = 0 ∧ 2^i*(2*m+1) ≤ n ∧ n < 2^i*(2*m+2)) ∧
    ∃ d b : ℕ, reach (k,n,h,r,d) ∧ d%2=1 ∧
      (2^(2*h)*n ≤ b ∧ b < 2^(2*h)*(n+1)) ∧
      2^(k-1) ≤ b+2^(k/3-2) ∧ b < 2^k ∧
      ∃ m : ℕ, 2^(k-1-d)*(2*m+1) ≤ b+2^(k/3-2) ∧ b < 2^(k-1-d)*(2*m+2)
  refine ⟨A,?_,?_,?_⟩
  · exact ⟨by decide,by decide,⟨0,1140819657,by decide,by decide,by decide⟩,
      5,2281639315,.refl,by decide,by decide,by decide,by decide,
      16,by decide,by decide⟩
  · intro k n h r z
    obtain ⟨_,_,⟨i,m,_,lo,_⟩,_⟩ := z
    exact lt_of_lt_of_le (by positivity) lo
  · intro k j q h r z
    obtain ⟨hk,hr,ev,d,b,rr,p,window,top,hb,low⟩ := z
    let u := h + (j+1)/2
    let v := (4*r+4*2^j-1)*2^((5*j+j%2)/2)
    let l := k+5*u+3
    let s := (if u%2=1 then 0 else d)+7*u+4
    have re : reach (if j%2=0 then (l,2^(l-1)+q-v,0,0,s) else (k,q,u,v,d)) :=
      Relation.ReflTransGen.tail rr ⟨k,j,q,h,r,d,rfl,rfl⟩
    have bound := residual j hr
    have cut := dropBlock window.1 window.2
    change if j%2=0 then A l (2^(l-1)+q-v) 0 0 else A k q u v
    split
    next hj =>
      rw [if_pos hj] at re bound
      have one : 16*u+12 ≤ k := small k j q h r d rr hj
      have many : l/3+s < l := frequent l _ s re
      rw [show 2*h+j+1 = 2*u+1 by unfold u; omega] at cut
      have g := pairStep hk p top hb low cut bound one rfl rfl many
      refine ⟨by unfold l; omega,by decide,g.2.2.2.2,s,2^(l-1)+q-v,re,g.1,?_,
        g.2.1,g.2.2.1,g.2.2.2.1⟩
      simp
    next hj =>
      rw [if_neg hj] at re bound
      rw [show 2*h+j+1 = 2*u by unfold u; omega] at cut
      exact ⟨hk,bound,bitContinues hj ev,d,b,re,p,cut,top,hb,low⟩

-- A common induction for ordinary gaps (u=0) and for a lower digit
-- string followed by a single gap of residue three at scale u.
-- Adapted from the two separate Reg and Wait decompositions in GapRoom.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/009e047ce169759d48afe90db47e73e2d51f3fdf/proofs/bb6-two-unused-counter.R1.H2.lean#L38-L40 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/009e047ce169759d48afe90db47e73e2d51f3fdf/proofs/bb6-two-unused-counter.R1.H2.lean#L44-L49 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/009e047ce169759d48afe90db47e73e2d51f3fdf/proofs/bb6-two-unused-counter.R1.H2.lean#L64-L83 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/009e047ce169759d48afe90db47e73e2d51f3fdf/proofs/bb6-two-unused-counter.R1.H2.lean#L90-L117 (via LTS Wiki)
set_option maxHeartbeats 1200000 in
theorem gapCode :
    ∃ Z : List ℕ → ℕ → ℕ → List ℕ → Prop,
      (∀ t, Z [] 0 0 t) ∧
      (∀ j t, Z ((5*j+3)::t) 0 (2^j) t) ∧
      (∀ i x n u t, Z x n u t → Z ((5*i+4)::x) (2^i*(2*n+1)) (2^i*(2*u)) t) ∧
      (∀ x n t, Z x n 0 t → (x = [] ∧ n = 0) ∨
        ∃ j y q, x = (5*j+4)::y ∧ n = 2^j*(2*q+1) ∧ Z y q 0 t) ∧
      ∀ x n u t, Z x n u t → ∃ i y, x = List.replicate i 4 ++ y ∧
        ((n+1=u ∧ u=2^i ∧ y=3::t) ∨
        (5 ≤ y.headD 5 ∧ ∃ m v, Z (if y.isEmpty then [] else (y.headD 0-5)::y.tail) m v t ∧
          n+1 = 2^i*(2*m+1) ∧ u = 2^i*(2*v))) := by
  let Z := fun (x : List ℕ) (n u : ℕ) (t : List ℕ) =>
    ∀ P : List ℕ → ℕ → ℕ → Prop, P [] 0 0 →
      (∀ j, P ((5*j+3)::t) 0 (2^j)) →
      (∀ i y m v, P y m v → P ((5*i+4)::y) (2^i*(2*m+1)) (2^i*(2*v))) → P x n u
  have nil : ∀ t, Z [] 0 0 t := fun _ _ a _ _ => a
  have mark : ∀ j t, Z ((5*j+3)::t) 0 (2^j) t := fun j _ _ _ b _ => b j
  have cons : ∀ i x n u t, Z x n u t → Z ((5*i+4)::x) (2^i*(2*n+1)) (2^i*(2*u)) t :=
    fun i x n u t h P a b c => c i x n u (h P a b c)
  refine ⟨Z,nil,mark,cons,?_,?_⟩
  · intro x n t z
    let I := fun y m v => v = 0 → (y = [] ∧ m = 0) ∨
      ∃ j a q, y = (5*j+4)::a ∧ m = 2^j*(2*q+1) ∧ Z a q 0 t
    have r : Z x n 0 t ∧ I x n 0 := by
      apply z (fun y m v => Z y m v t ∧ I y m v)
      · exact ⟨nil t,fun _ => .inl ⟨rfl,rfl⟩⟩
      · intro j
        exact ⟨mark j t,fun h => ((by positivity : 0 < (2:ℕ)^j).ne' h).elim⟩
      · intro i y m v h
        refine ⟨cons i y m v t h.1,fun e => .inr ⟨i,y,m,rfl,rfl,?_⟩⟩
        have hv : v = 0 := by
          by_contra! ne
          exact (by positivity : 0 < (2:ℕ)^i*(2*v)).ne' e
        rw [← hv]
        exact h.1
    exact r.2 rfl
  intro x n u t z
  let C := fun (x : List ℕ) (n u : ℕ) => ∃ i y, x = List.replicate i 4 ++ y ∧
    ((n+1=u ∧ u=2^i ∧ y=3::t) ∨
    (5 ≤ y.headD 5 ∧ ∃ m v, Z (if y.isEmpty then [] else (y.headD 0-5)::y.tail) m v t ∧
      n+1 = 2^i*(2*m+1) ∧ u = 2^i*(2*v)))
  have r : Z x n u t ∧ C x n u := by
    apply z (fun y m v => Z y m v t ∧ C y m v)
    · exact ⟨nil t,0,[],rfl,.inr ⟨le_rfl,0,0,nil t,rfl,rfl⟩⟩
    · intro j
      refine ⟨mark j t,0,(5*j+3)::t,rfl,?_⟩
      cases j with
      | zero => exact .inl ⟨rfl,rfl,rfl⟩
      | succ j =>
        have e : (if ((5*(j+1)+3)::t).isEmpty then [] else
            (((5*(j+1)+3)::t).headD 0-5)::((5*(j+1)+3)::t).tail) = (5*j+3)::t := by
          simp [List.headD]; omega
        refine .inr ⟨by simp [List.headD]; omega,0,2^j,?_,rfl,by rw [pow_succ]; ring⟩
        rw [e]; exact mark j t
    · intro i y m v h
      refine ⟨cons i y m v t h.1,?_⟩
      cases i with
      | succ i =>
        refine ⟨0,(5*(i+1)+4)::y,rfl,.inr ⟨by simp [List.headD]; omega,2^i*(2*m+1),2^i*(2*v),?_,?_,?_⟩⟩
        · have e : (if ((5*(i+1)+4)::y).isEmpty then [] else
              (((5*(i+1)+4)::y).headD 0-5)::((5*(i+1)+4)::y).tail) = (5*i+4)::y := by
            simp [List.headD]; omega
          rw [e]; exact cons i y m v t h.1
        · rw [pow_succ]; ring
        · rw [pow_succ]; ring
      | zero =>
        obtain ⟨j,l,ey,c⟩ := h.2
        refine ⟨j+1,l,by rw [ey,List.replicate_succ]; rfl,?_⟩
        rcases c with ⟨a,b,g⟩|⟨a,b,q,hq,f,g⟩
        · refine .inl ⟨by simp; omega,by rw [pow_succ]; simp; omega,g⟩
        · refine .inr ⟨a,b,q,hq,?_,?_⟩
          · rw [pow_succ]
            linear_combination 2*f
          · rw [pow_succ,g]; ring
  exact r.2

-- Little endian right words. The carry split includes the exact free room.
-- Adapted from GapRoom.val, GapRoom.carry and GapRoom.shifted.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/009e047ce169759d48afe90db47e73e2d51f3fdf/proofs/bb6-two-unused-counter.R1.H2.lean#L31-L33 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/009e047ce169759d48afe90db47e73e2d51f3fdf/proofs/bb6-two-unused-counter.R1.H2.lean#L166-L188 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/009e047ce169759d48afe90db47e73e2d51f3fdf/proofs/bb6-two-unused-counter.R1.H2.lean#L199-L208 (via LTS Wiki)
theorem wordCode :
    ∃ V : List Bool → ℕ,
      (∀ w, V w = w.foldr (fun b v => 2*v+b.toNat) 0) ∧
      (∀ b t, V (b::t) = 2*V t+b.toNat) ∧
      (∀ j t, V (List.replicate j false ++ t) = 2^j * V t) ∧
      ∀ w, (w = List.replicate w.length true ∧ V w + 1 = 2^w.length) ∨
       ∃ j t, w = List.replicate j true ++ false::t ∧
         V (List.replicate j false ++ true::t) = V w+1 ∧ V w+1 < 2^w.length := by
  let V := fun w : List Bool => w.foldr (fun b v => 2*v+b.toNat) 0
  have one : ∀ b t, V (b::t) = 2*V t+b.toNat := fun _ _ => rfl
  have lt (w) : V w < 2^w.length := by
    induction w with
    | nil => decide
    | cons b t ih =>
      rw [one,List.length_cons,pow_succ]
      cases b <;> simp <;> omega
  refine ⟨V,fun _ => rfl,one,?_,?_⟩
  · intro j t
    induction j with
    | zero => simp
    | succ j ih =>
      rw [List.replicate_succ,List.cons_append,one,ih,pow_succ]
      simp; ring
  intro w
  induction w with
  | nil => exact .inl ⟨rfl,rfl⟩
  | cons b w ih =>
    cases b
    · refine .inr ⟨0,w,rfl,?_,?_⟩
      · change V (true::w) = V (false::w)+1
        simp [one]
      · rw [one,List.length_cons,pow_succ]
        have := lt w
        simp; omega
    · rcases ih with ⟨e,f⟩|⟨j,t,e,f,g⟩
      · refine .inl ⟨?_,?_⟩
        · rw [List.length_cons,List.replicate_succ]
          exact congrArg (List.cons true) e
        · rw [one,List.length_cons,pow_succ]; simp; omega
      · refine .inr ⟨j+1,t,?_,?_,?_⟩
        · rw [List.replicate_succ,List.cons_append,← e]
        · rw [List.replicate_succ,List.cons_append,one,one,f]; simp; omega
        · rw [one,List.length_cons,pow_succ]; simp; omega

-- Skip a whole string of ordinary increments without running the machine.
-- For a pending gap the inequality n+p < u keeps the marker untouched.
theorem fillDigits (Z : List ℕ → ℕ → ℕ → List ℕ → Prop)
    (cons : ∀ i x n u t, Z x n u t → Z ((5*i+4)::x) (2^i*(2*n+1)) (2^i*(2*u)) t)
    (cut : ∀ x n u t, Z x n u t → ∃ i y, x = List.replicate i 4 ++ y ∧
        ((n+1=u ∧ u=2^i ∧ y=3::t) ∨
        (5 ≤ y.headD 5 ∧ ∃ m v, Z (if y.isEmpty then [] else (y.headD 0-5)::y.tail) m v t ∧
          n+1 = 2^i*(2*m+1) ∧ u = 2^i*(2*v))))
    (V : List Bool → ℕ) (carry : ∀ w, (w = List.replicate w.length true ∧ V w + 1 = 2^w.length) ∨
       ∃ j t, w = List.replicate j true ++ false::t ∧
         V (List.replicate j false ++ true::t) = V w+1 ∧ V w+1 < 2^w.length)
    (F : List ℕ → Bool → List Bool → ℕ → Prop)
    (down : ∀ x a w b, F x a w (b+1) → F x a w b)
    (inc : ∀ i (y : List ℕ) a j w b, 5 ≤ y.headD 5 →
      F ((5*i+4)::(if y.isEmpty then [] else (y.headD 0-5)::y.tail))
        a (List.replicate j false ++ true::w) b →
      F (List.replicate i 4 ++ y) a (List.replicate j true ++ false::w) (b+1)) :
    ∀ (x : List ℕ) (a : Bool) (w : List Bool) (n u : ℕ) (t : List ℕ) (p : ℕ),
      Z x n u t → V w+p < 2^w.length → (u=0 ∨ n+p < u) →
      ∃ y v, Z y (n+p) u t ∧ V v = V w+p ∧ v.length = w.length ∧
        ∀ b, F y a v b → F x a w b := by
  intro x a w n u t p
  induction p generalizing x n w with
  | zero => exact fun h _ _ => ⟨x,w,h,rfl,rfl,fun _ f => f⟩
  | succ p ih =>
    intro h less free
    obtain ⟨i,y,rfl,s⟩ := cut x n u t h
    rcases s with ⟨e,_,_⟩|⟨hi,m,l,g,hn,hu⟩
    · omega
    rcases carry w with ⟨_,f⟩|⟨j,v,rfl,f,_⟩
    · omega
    let r := (5*i+4)::(if y.isEmpty then [] else (y.headD 0-5)::y.tail)
    let z := List.replicate j false ++ true::v
    have u1 : Z r (n+1) u t := by rw [hn,hu]; exact cons i _ m l t g
    have lw : z.length = (List.replicate j true ++ false::v).length := by simp [z]
    have vz : V z = V (List.replicate j true ++ false::v)+1 := f
    obtain ⟨r',w',g',f',l',back⟩ := ih r z (n+1) u1 (by rw [lw,vz]; omega) (by omega)
    rw [show n+1+p=n+(p+1) by omega] at g'
    refine ⟨r',w',g',by omega,l'.trans lw,?_⟩
    intro b e
    exact down _ _ _ _ (inc i y a j v b hi (back b e))

theorem splitUnique {i j a b : ℕ}
    (eq : 2^i*(2*a+1) = 2^j*(2*b+1)) : i = j ∧ a = b := by
  have lt (i j a b : ℕ) (e : 2^i*(2*a+1) = 2^j*(2*b+1)) : j ≤ i := by
    by_contra! h
    have u : (2:ℕ)^j = 2^i*(2*2^(j-i-1)) := by
      rw [← pow_succ',← pow_add,show i+(j-i-1+1)=j by omega]
    rw [u,mul_assoc] at e
    have z := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < (2:ℕ)^i) e
    rw [mul_assoc] at z
    omega
  have ij := le_antisymm (lt _ _ _ _ eq.symm) (lt _ _ _ _ eq)
  subst j
  exact ⟨rfl,by have := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < (2:ℕ)^i) eq; omega⟩

theorem uniqueRegular (Z : List ℕ → ℕ → ℕ → List ℕ → Prop)
    (inv : ∀ x n t, Z x n 0 t → (x = [] ∧ n = 0) ∨
        ∃ j y q, x = (5*j+4)::y ∧ n = 2^j*(2*q+1) ∧ Z y q 0 t)
    {x y : List ℕ} {n : ℕ} (z : Z x n 0 []) (g : Z y n 0 []) : x = y := by
  induction x generalizing n y with
  | nil =>
    rcases inv _ _ _ z with ⟨_,rfl⟩|⟨i,t,q,e,_⟩
    · rcases inv _ _ _ g with ⟨rfl,_⟩|⟨i,t,q,_,e,_⟩
      · rfl
      · exact False.elim ((by positivity : 0 < (2:ℕ)^i*(2*q+1)).ne e)
    · cases e
  | cons a x ih =>
    rcases inv _ _ _ z with ⟨e,_⟩|⟨i,t,q,e,rfl,z⟩
    · cases e
    cases e
    rcases inv _ _ _ g with ⟨_,e⟩|⟨j,t,r,rfl,f,g⟩
    · exact False.elim ((by positivity : 0 < (2:ℕ)^i*(2*q+1)).ne' e)
    obtain ⟨rfl,rfl⟩ := splitUnique f
    exact congrArg (List.cons _) (ih z g)

-- Ordinary counting up to and including the very first right overflow.
theorem overflowDigits (Z : List ℕ → ℕ → ℕ → List ℕ → Prop)
    (cut : ∀ x n u t, Z x n u t → ∃ i y, x = List.replicate i 4 ++ y ∧
        ((n+1=u ∧ u=2^i ∧ y=3::t) ∨
        (5 ≤ y.headD 5 ∧ ∃ m v, Z (if y.isEmpty then [] else (y.headD 0-5)::y.tail) m v t ∧
          n+1 = 2^i*(2*m+1) ∧ u = 2^i*(2*v))))
    (V : List Bool → ℕ) (carry : ∀ w, (w = List.replicate w.length true ∧ V w + 1 = 2^w.length) ∨
       ∃ j t, w = List.replicate j true ++ false::t ∧
         V (List.replicate j false ++ true::t) = V w+1 ∧ V w+1 < 2^w.length)
    (F : List ℕ → Bool → List Bool → ℕ → Prop)
    (fill : ∀ (x : List ℕ) (a : Bool) (w : List Bool) (n u : ℕ) (t : List ℕ) (p : ℕ),
      Z x n u t → V w+p < 2^w.length → (u=0 ∨ n+p < u) →
      ∃ y v, Z y (n+p) u t ∧ V v = V w+p ∧ v.length = w.length ∧
        ∀ b, F y a v b → F x a w b)
    (wrap : ∀ i (y : List ℕ) k b, 5 ≤ y.headD 5 →
      F ((5*i+3)::(if y.isEmpty then [] else (y.headD 0-5)::y.tail))
        true (List.replicate k false ++ [true]) b →
      F (List.replicate i 4 ++ y) false (List.replicate k true) (b+1))
    (flag : ∀ i (y : List ℕ) k b, 5 ≤ y.headD 5 →
      F ((5*i+5)::(if y.isEmpty then [] else (y.headD 0-5)::y.tail))
        false (List.replicate (k-1) false ++ [true]) b →
      F (List.replicate i 4 ++ y) true (List.replicate k true) (b+1)) :
    ∀ (x : List ℕ) (a : Bool) (w : List Bool) (n k N : ℕ),
      Z x n 0 [] → w.length=k → V w < 2^k → N+V w=n+2^k →
      ∃ i t q, N = 2^i*(2*q+1) ∧ Z t q 0 [] ∧
        ∀ b, F ((5*i+(if a then 5 else 3))::t) (!a)
          (List.replicate (if a then k-1 else k) false ++ [true]) b → F x a w (b+1) := by
  intro x a w n k N z len lt eq
  let p := 2^k-V w-1
  have ep : V w+p+1 = 2^k := by unfold p; omega
  obtain ⟨y,v,gy,vv,lv,go⟩ := fill x a w n 0 [] p z (by rw [len]; omega) (.inl rfl)
  have lk := lv.trans len
  have ev : v = List.replicate k true := by
    rcases carry v with ⟨h,_⟩|⟨j,t,_,_,f⟩
    · exact h.trans (by rw [lk])
    · rw [lk] at f; omega
  obtain ⟨i,s,ey,g⟩ := cut y _ _ _ gy
  rcases g with ⟨u,_,_⟩|⟨ge,q,l,h,u,r⟩
  · omega
  have hl : l=0 := by
    by_contra! ne
    exact (by positivity : 0 < (2:ℕ)^i*(2*l)).ne r
  subst l
  refine ⟨i,_,q,by omega,h,?_⟩
  intro b next
  apply go
  rw [ey,ev]
  cases a
  · exact wrap i s k b ge next
  · exact flag i s k b ge next

-- One arithmetic edge. The (2^j-1) additions fit, so the pending gap
-- becomes exposed before another overflow. The final carry is strict.
theorem shiftDigits (Z : List ℕ → ℕ → ℕ → List ℕ → Prop)
    (mark : ∀ j t, Z ((5*j+3)::t) 0 (2^j) t)
    (cut : ∀ x n u t, Z x n u t → ∃ i y, x = List.replicate i 4 ++ y ∧
        ((n+1=u ∧ u=2^i ∧ y=3::t) ∨
        (5 ≤ y.headD 5 ∧ ∃ m v, Z (if y.isEmpty then [] else (y.headD 0-5)::y.tail) m v t ∧
          n+1 = 2^i*(2*m+1) ∧ u = 2^i*(2*v))))
    (V : List Bool → ℕ) (one : ∀ b t, V (b::t) = 2*V t+b.toNat) (off : ∀ j t, V (List.replicate j false ++ t) = 2^j * V t)
    (F : List ℕ → Bool → List Bool → ℕ → Prop)
    (fill : ∀ (x : List ℕ) (a : Bool) (w : List Bool) (n u : ℕ) (t : List ℕ) (p : ℕ),
      Z x n u t → V w+p < 2^w.length → (u=0 ∨ n+p < u) →
      ∃ y v, Z y (n+p) u t ∧ V v = V w+p ∧ v.length = w.length ∧
        ∀ b, F y a v b → F x a w b)
    (slide : ∀ j (t : List ℕ) w b,
      F (if j%2=0 then t else if t.isEmpty then [] else (t.headD 0-1)::t.tail)
        (if j%2=0 then false else true)
        (List.replicate ((5*j+j%2)/2) false ++ true::true::w) b →
      F (List.replicate j 4 ++ 3::t) true w (b+1)) :
    ∀ j (t : List ℕ) (w : List Bool), V w + 2^j ≤ 2^w.length →
      ∃ z : List Bool, z.length = w.length+2+(5*j+j%2)/2 ∧
        V z = (4*V w+4*2^j-1)*2^((5*j+j%2)/2) ∧
        ∀ b, F (if j%2=0 then t else if t.isEmpty then [] else (t.headD 0-1)::t.tail)
          (if j%2=0 then false else true) z b → F ((5*j+3)::t) true w (b+1) := by
  intro j t w room
  have pj : 0 < 2^j := by positivity
  obtain ⟨x,v,h,ev,lv,back⟩ :=
    fill _ true w _ _ _ (2^j-1) (mark j t) (by omega) (.inr (by omega))
  obtain ⟨i,y,ex,hc⟩ := cut x _ _ _ h
  rcases hc with ⟨_,e,rfl⟩|⟨_,n,u,_,a,c⟩
  · have ij : j = i := by
      have hlt := Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ)) (m:=j) (n:=i)
      have hgt := Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ)) (m:=i) (n:=j)
      omega
    subst i
    let g := (5*j+j%2)/2
    refine ⟨List.replicate g false ++ true::true::v,?_,?_,?_⟩
    · simp [lv,g]; omega
    · rw [off,one,one,mul_comm]
      have eq : 2*(2*V v+true.toNat)+true.toNat = 4*V w+4*2^j-1 := by
        simp; omega
      rw [eq]
    · intro b step
      apply back
      rw [ex]
      exact slide j t v b step
  · have eq : 2^i*(2*n+1) = 2^i*(2*u) := by omega
    have := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < (2:ℕ)^i) eq
    omega

-- Capacity is propagated exactly, with strict room for the remaining left tail.
theorem roomAfter {k h j q r m : ℕ} (e : m = 2^(k+5*h)+r)
    (g : r+2^j*(2*q+1) ≤ 2^(k+5*h)) :
    let p := (5*j+j%2)/2
    let v := (4*r+4*2^j-1)*2^p
    let b := k+5*h+2+p
    m+2^j ≤ 2^(k+5*h+1) ∧
    (4*m+4*2^j-1)*2^p = 2^b+v ∧ v+q < 2^b := by
  let p := (5*j+j%2)/2
  have hj : 0 < 2^j := by positivity
  have pq : 2^j+q ≤ 2^j*(2*q+1) := by nlinarith [Nat.le_mul_of_pos_left q hj]
  refine ⟨by rw [pow_succ]; omega,?_,?_⟩
  · change (4*m+4*2^j-1)*2^p = 2^(k+5*h+2+p)+(4*r+4*2^j-1)*2^p
    rw [pow_add _ _ p,pow_add _ _ 2,← add_mul]
    congr 1
    rw [show (2:ℕ)^2 = 4 by decide]
    omega
  · change (4*r+4*2^j-1)*2^p+q < 2^(k+5*h+2+p)
    rw [pow_add _ _ p,pow_add _ _ 2]
    have y : 4*r+4*2^j-1+q < 2^(k+5*h)*2^2 := by rw [show (2:ℕ)^2 = 4 by decide]; omega
    have z := Nat.mul_lt_mul_of_pos_right y (by positivity : 0 < (2:ℕ)^p)
    rw [add_mul] at z
    exact lt_of_le_of_lt (Nat.add_le_add_left (Nat.le_mul_of_pos_right q (by positivity)) _) z

theorem normalizeEven {B q v : ℕ} (g : v+q < 2^B) :
    2^B+v < 2^(B+1) ∧ 2^B+q-v+(2^B+v) = q+2^(B+1) ∧ 2^B+q-v ≤ 2^(B+1) := by
  rw [pow_succ]
  omega

theorem normalizeOdd {j k h : ℕ} (p : j%2 ≠ 0) :
    k+5*h+2+(5*j+j%2)/2 = k+5*(h+(j+1)/2) := by omega

theorem nextLength {j k h : ℕ} (p : j%2 = 0) :
    k+5*h+2+(5*j+j%2)/2+1 = k+5*(h+(j+1)/2)+3 := by omega

theorem fromRegular (Z : List ℕ → ℕ → ℕ → List ℕ → Prop) (V : List Bool → ℕ)
    (power : ∀ k, V (List.replicate k false ++ [true]) = 2^k)
    (F : List ℕ → Bool → List Bool → ℕ → Prop)
    (down : ∀ x a w b, F x a w (b+1) → F x a w b)
    (toTop : ∀ (x : List ℕ) (a : Bool) (w : List Bool) (n k N : ℕ),
      Z x n 0 [] → w.length=k → V w < 2^k → N+V w=n+2^k →
      ∃ i t q, N = 2^i*(2*q+1) ∧ Z t q 0 [] ∧
        ∀ b, F ((5*i+(if a then 5 else 3))::t) (!a)
          (List.replicate (if a then k-1 else k) false ++ [true]) b → F x a w (b+1))
    (A : ℕ → ℕ → ℕ → ℕ → Prop) (b : ℕ) (pending : ∀ (k h r j q : ℕ) (t : List ℕ) (w : List Bool),
      Z t q 0 [] → A k (2^j*(2*q+1)) h r →
      w.length = k+5*h+1 → V w = 2^(k+5*h)+r →
      r + 2^j*(2*q+1) ≤ 2^(k+5*h) → F ((5*j+3)::t) true w b) :
    ∀ x (w : List Bool) n k N, Z x n 0 [] → A k N 0 0 → w.length = k →
      V w < 2^k → N+V w=n+2^k → N ≤ 2^k → F x false w b := by
  intro x w n k N z a len lt eq cap
  obtain ⟨j,t,q,rfl,g,back⟩ := toTop x false w n k N z len lt eq
  apply down
  apply back
  exact pending k 0 0 j q t _ g a (by simp) (by simp [power]) (by simpa using cap)

-- Induction is on the requested safety horizon b, even if the actual
-- number of individual tape moves between macro states is unbounded.
set_option maxHeartbeats 1800000 in
theorem runDigits (Z : List ℕ → ℕ → ℕ → List ℕ → Prop)
    (inv : ∀ x n t, Z x n 0 t → (x = [] ∧ n = 0) ∨
        ∃ j y q, x = (5*j+4)::y ∧ n = 2^j*(2*q+1) ∧ Z y q 0 t)
    (V : List Bool → ℕ)
    (power : ∀ k, V (List.replicate k false ++ [true]) = 2^k)
    (F : List ℕ → Bool → List Bool → ℕ → Prop)
    (base : ∀ x a w, F x a w 0)
    (down : ∀ x a w b, F x a w (b+1) → F x a w b)
    (toTop : ∀ (x : List ℕ) (a : Bool) (w : List Bool) (n k N : ℕ),
      Z x n 0 [] → w.length=k → V w < 2^k → N+V w=n+2^k →
      ∃ i t q, N = 2^i*(2*q+1) ∧ Z t q 0 [] ∧
        ∀ b, F ((5*i+(if a then 5 else 3))::t) (!a)
          (List.replicate (if a then k-1 else k) false ++ [true]) b → F x a w (b+1))
    (shift : ∀ j (t : List ℕ) (w : List Bool), V w + 2^j ≤ 2^w.length →
      ∃ z : List Bool, z.length = w.length+2+(5*j+j%2)/2 ∧
        V z = (4*V w+4*2^j-1)*2^((5*j+j%2)/2) ∧
        ∀ b, F (if j%2=0 then t else if t.isEmpty then [] else (t.headD 0-1)::t.tail)
          (if j%2=0 then false else true) z b → F ((5*j+3)::t) true w (b+1))
    (A : ℕ → ℕ → ℕ → ℕ → Prop)
    (pos : ∀ k n h r, A k n h r → 0 < n)
    (advance : ∀ k j q h r, A k (2^j*(2*q+1)) h r →
        let u := h + (j+1)/2
        let v := (4*r+4*2^j-1)*2^((5*j+j%2)/2)
        let l := k+5*u+3
        if j%2=0 then A l (2^(l-1)+q-v) 0 0 else A k q u v) :
    ∀ b, ∀ x (w : List Bool) n k N, Z x n 0 [] → A k N 0 0 → w.length = k →
      V w < 2^k → N+V w=n+2^k → N ≤ 2^k → F x false w b := by
  suffices pend : ∀ b, ∀ (k h r j q : ℕ) (t : List ℕ) (w : List Bool),
      Z t q 0 [] → A k (2^j*(2*q+1)) h r →
      w.length = k+5*h+1 → V w = 2^(k+5*h)+r →
      r + 2^j*(2*q+1) ≤ 2^(k+5*h) → F ((5*j+3)::t) true w b from
    fun b => fromRegular Z V power F down toTop A b (pend b)
  intro b
  induction b with
  | zero => exact fun _ _ _ _ _ _ _ _ _ _ _ _ => base _ _ _
  | succ b ih =>
    intro k h r j q t w z a len ew cap
    have eq := roomAfter ew cap
    obtain ⟨v,lv,ev,back⟩ := shift j t w (by rw [len]; exact eq.1)
    rw [len] at lv
    let B := k+5*h+2+(5*j+j%2)/2
    let u := h+(j+1)/2
    let R := (4*r+4*2^j-1)*2^((5*j+j%2)/2)
    have len' : v.length = B+1 := by unfold B; omega
    have val' : V v = 2^B+R := ev.trans eq.2.1
    have room : R+q < 2^B := eq.2.2
    have nxt := advance k j q h r a
    change if j%2=0 then A (k+5*u+3) (2^(k+5*u+3-1)+q-R) 0 0 else A k q u R at nxt
    apply back
    by_cases hj : j%2=0
    · rw [if_pos hj,if_pos hj]
      rw [if_pos hj,← nextLength (k:=k) (h:=h) hj] at nxt
      change A (B+1) (2^B+q-R) 0 0 at nxt
      obtain ⟨l,e,c⟩ := normalizeEven room
      apply fromRegular Z V power F down toTop A b ih t v q (B+1) _ z nxt len'
      · rw [val']; exact l
      · rw [val']; exact e
      · exact c
    · rw [if_neg hj,if_neg hj]
      rw [if_neg hj] at nxt
      have hq := pos _ _ _ _ nxt
      rcases inv t q [] z with ⟨_,bad⟩|⟨i,y,m,rfl,rfl,g⟩
      · omega
      have reduce : (if ((5*i+4)::y).isEmpty then [] else
          (((5*i+4)::y).headD 0-1)::((5*i+4)::y).tail) = (5*i+3)::y := by
        simp [List.headD]
      rw [reduce]
      have e : B = k+5*u := normalizeOdd hj
      apply ih k u R i m y v g nxt
      · rw [← e]; exact len'
      · rw [← e]; exact val'
      · rw [← e]; exact room.le

-- Separate the two unary runs. Everything after this point uses the
-- precise gap map of the parent, including the transient leading zero.
theorem splitFours (i : ℕ) (y : List ℕ) (g : y.headD 5 ≠ 4) :
    ((List.replicate i 4 ++ y).takeWhile (· == 4)).length = i ∧
    (List.replicate i 4 ++ y).dropWhile (· == 4) = y := by
  induction i with
  | zero =>
    cases y with
    | nil => decide
    | cons a y =>
      have u : (a==4)=false := by simpa [List.headD] using g
      simp [u]
  | succ i ih =>
    rw [List.replicate_succ,List.cons_append]
    exact ⟨congrArg Nat.succ ih.1,ih.2⟩

theorem splitTrues (j : ℕ) (w : List Bool) (h : w.headD false = false) :
    ((List.replicate j true ++ w).takeWhile id).length = j ∧
    (List.replicate j true ++ w).dropWhile id = w := by
  induction j with
  | zero =>
    cases w with
    | nil => decide
    | cons b t =>
      change b=false at h
      subst b; exact ⟨rfl,rfl⟩
  | succ j ih =>
    rw [List.replicate_succ,List.cons_append]
    exact ⟨congrArg Nat.succ ih.1,ih.2⟩

-- The ordinary branch uses the leading-four split from GapRoom.incPlain.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/009e047ce169759d48afe90db47e73e2d51f3fdf/proofs/bb6-two-unused-counter.R1.H2.lean#L220-L224 (via LTS Wiki)
set_option maxHeartbeats 1800000 in
theorem gapMoves :
  let off := fun (i : ℕ) => List.replicate i false
  let slide := fun (h : ℕ) (t : List ℕ) (a : Bool) (w : List Bool) =>
    (List.replicate (h%2) 0 ++ t, if h=2 then true else false,
      if h=2 then a::w else off (h/2-2) ++ true::a::w)
  let sub := fun (n : ℕ) (x : List ℕ) => if x.isEmpty then [] else (x.headD 0 - n)::x.tail
  let plain := fun (s j : ℕ) (t : List ℕ) (v : List Bool) (a b : Bool) =>
    ((if b then s+4 else if a then s+5 else s+3)::t, if b then a else !a,
      if b then off j ++ true::v else if a then off (j-1) ++ [true] else off j ++ [true])
  let move := fun (z : List ℕ × Bool × List Bool) =>
    let i := (z.1.takeWhile (· == 4)).length
    let x := z.1.dropWhile (· == 4)
    let a := z.2.1
    let w := z.2.2
    let j := (w.takeWhile id).length
    let y := w.dropWhile id
    if x.headD 5 = 0 then slide (5*i+2) (sub 1 x.tail) a w
    else if x.headD 5 = 3 then slide (5*i+4) x.tail a w
    else plain (5*i) j (sub 5 x) y.tail a (!y.isEmpty)
  ∀ F : List ℕ → Bool → List Bool → ℕ → Prop,
    (∀ x a w b, F x a w (b+1) → F x a w b) →
    (∀ (x : List ℕ) a w y c v b,
      ((x.dropWhile (· == 4)).headD 5 ≠ 1 ∧ (x.dropWhile (· == 4)).headD 5 ≠ 2) →
      move (x,a,w) = (y,c,v) → F y c v b → F x a w (b+1)) →
    (∀ i (y : List ℕ) a j w b, 5 ≤ y.headD 5 →
      F ((5*i+4)::(if y.isEmpty then [] else (y.headD 0-5)::y.tail))
        a (List.replicate j false ++ true::w) b →
      F (List.replicate i 4 ++ y) a (List.replicate j true ++ false::w) (b+1)) ∧
    (∀ i (y : List ℕ) k b, 5 ≤ y.headD 5 →
      F ((5*i+3)::(if y.isEmpty then [] else (y.headD 0-5)::y.tail))
        true (List.replicate k false ++ [true]) b →
      F (List.replicate i 4 ++ y) false (List.replicate k true) (b+1)) ∧
    (∀ i (y : List ℕ) k b, 5 ≤ y.headD 5 →
      F ((5*i+5)::(if y.isEmpty then [] else (y.headD 0-5)::y.tail))
        false (List.replicate (k-1) false ++ [true]) b →
      F (List.replicate i 4 ++ y) true (List.replicate k true) (b+1)) ∧
    (∀ j (t : List ℕ) w b,
      F (if j%2=0 then t else if t.isEmpty then [] else (t.headD 0-1)::t.tail)
        (if j%2=0 then false else true)
        (List.replicate ((5*j+j%2)/2) false ++ true::true::w) b →
      F (List.replicate j 4 ++ 3::t) true w (b+1)) := by
  intro off slide sub plain move F down step
  have regular (i : ℕ) (y : List ℕ) (a : Bool) (j : ℕ) (w : List Bool)
      (g : 5 ≤ y.headD 5) (h : w.headD false = false) :
      move (List.replicate i 4 ++ y,a,List.replicate j true ++ w) =
        plain (5*i) j (sub 5 y) w.tail a (!w.isEmpty) := by
    obtain ⟨l,r⟩ := splitFours i y (by omega)
    obtain ⟨b,c⟩ := splitTrues j w h
    unfold move
    dsimp only
    rw [l,r,b,c,if_neg (by omega : y.headD 5 ≠ 0),if_neg (by omega : y.headD 5 ≠ 3)]
  have safe (i : ℕ) (y : List ℕ) (g : 5 ≤ y.headD 5) :
      ((List.replicate i 4 ++ y).dropWhile (· == 4)).headD 5 ≠ 1 ∧
      ((List.replicate i 4 ++ y).dropWhile (· == 4)).headD 5 ≠ 2 := by
    rw [(splitFours i y (by omega)).2]
    omega
  refine ⟨?_,?_,?_,?_⟩
  · intro i y a j w b ge e
    exact step _ _ _ _ _ _ b (safe i y ge) (regular i y a j (false::w) ge rfl) e
  · intro i y k b ge e
    have m := regular i y false k [] ge rfl
    rw [List.append_nil] at m
    exact step _ _ _ _ _ _ b (safe i y ge) m e
  · intro i y k b ge e
    have m := regular i y true k [] ge rfl
    rw [List.append_nil] at m
    exact step _ _ _ _ _ _ b (safe i y ge) m e
  intro j t w b e
  obtain ⟨l,r⟩ := splitFours j (3::t) (by change (3:ℕ) ≠ 4; decide)
  have m : move (List.replicate j 4 ++ 3::t,true,w) = slide (5*j+4) t true w := by
    unfold move
    dsimp only
    rw [l,r]
    rfl
  have ok : ((List.replicate j 4 ++ 3::t).dropWhile (· == 4)).headD 5 ≠ 1 ∧
      ((List.replicate j 4 ++ 3::t).dropWhile (· == 4)).headD 5 ≠ 2 := by
    rw [r]; exact ⟨by change (3:ℕ) ≠ 1; decide,by change (3:ℕ) ≠ 2; decide⟩
  unfold slide at m
  rw [if_neg (by omega : 5*j+4 ≠ 2),if_neg (by omega : 5*j+4 ≠ 2)] at m
  by_cases hj : j%2=0
  · rw [show (5*j+4)%2=0 by omega,show (5*j+4)/2-2 = (5*j+j%2)/2 by omega] at m
    rw [if_pos hj,if_pos hj] at e
    exact step _ _ _ _ _ _ b ok m e
  · rw [if_neg hj,if_neg hj] at e
    let v := off ((5*j+4)/2-2) ++ true::true::w
    rw [show (5*j+4)%2=1 by omega] at m
    have u : move (0::t,false,v) = (sub 1 t,true,false::v) := by simp [move,List.takeWhile,List.dropWhile,List.headD,slide]
    rw [show (5*j+j%2)/2 = (5*j+4)/2-2+1 by omega,List.replicate_succ,List.cons_append] at e
    have f : F (0::t) false v (b+1) := step _ _ _ _ _ _ b (by change (0:ℕ) ≠ 1 ∧ (0:ℕ) ≠ 2; decide) u e
    exact step _ _ _ _ _ _ b ok m (down _ _ _ b f)

-- Only the two very short exceptional pieces of the initialization are
-- evaluated directly. The intervening 26072 gap moves use overflowDigits.
theorem walkBefore (move : List ℕ × Bool × List Bool → List ℕ × Bool × List Bool)
    (F : List ℕ → Bool → List Bool → ℕ → Prop) (down : ∀ x a w b, F x a w (b+1) → F x a w b)
    (step : ∀ (x : List ℕ) a w y c v b,
      ((x.dropWhile (· == 4)).headD 5 ≠ 1 ∧ (x.dropWhile (· == 4)).headD 5 ≠ 2) →
      move (x,a,w) = (y,c,v) → F y c v b → F x a w (b+1)) (n : ℕ) (x : List ℕ) (a : Bool) (w : List Bool)
    (y : List ℕ) (c : Bool) (v : List Bool)
    (e : move^[n] (x,a,w) = (y,c,v))
    (h : ∀ i : Fin n, let r := (move^[i.val] (x,a,w)).1.dropWhile (· == 4)
      r.headD 5 ≠ 1 ∧ r.headD 5 ≠ 2) :
    ∀ b, F y c v b → F x a w b := by
  induction n generalizing x a w with
  | zero =>
    change (x,a,w) = (y,c,v) at e
    cases e
    exact fun _ z => z
  | succ n ih =>
    intro b z
    obtain ⟨r,d,s,hr⟩ : ∃ r d s, move (x,a,w) = (r,d,s) := ⟨_,_,_,rfl⟩
    rw [Function.iterate_succ_apply,hr] at e
    apply down
    apply step _ _ _ r d s b (h ⟨0,by omega⟩) hr
    refine ih r d s e ?_ b z
    intro i
    have g := h i.succ
    dsimp only [Fin.val_succ] at g
    rw [Function.iterate_succ_apply,hr] at g
    exact g

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem shortSegments :
  let off := fun (i : ℕ) => List.replicate i false
  let slide := fun (h : ℕ) (t : List ℕ) (a : Bool) (w : List Bool) =>
    (List.replicate (h%2) 0 ++ t, if h=2 then true else false,
      if h=2 then a::w else off (h/2-2) ++ true::a::w)
  let sub := fun (n : ℕ) (x : List ℕ) => if x.isEmpty then [] else (x.headD 0 - n)::x.tail
  let plain := fun (s j : ℕ) (t : List ℕ) (v : List Bool) (a b : Bool) =>
    ((if b then s+4 else if a then s+5 else s+3)::t, if b then a else !a,
      if b then off j ++ true::v else if a then off (j-1) ++ [true] else off j ++ [true])
  let move := fun (z : List ℕ × Bool × List Bool) =>
    let i := (z.1.takeWhile (· == 4)).length
    let x := z.1.dropWhile (· == 4)
    let a := z.2.1
    let w := z.2.2
    let j := (w.takeWhile id).length
    let y := w.dropWhile id
    if x.headD 5 = 0 then slide (5*i+2) (sub 1 x.tail) a w
    else if x.headD 5 = 3 then slide (5*i+4) x.tail a w
    else plain (5*i) j (sub 5 x) y.tail a (!y.isEmpty)
  ∀ F : List ℕ → Bool → List Bool → ℕ → Prop, (∀ x a w b, F x a w (b+1) → F x a w b) →
    (∀ (x : List ℕ) a w y c v b,
      ((x.dropWhile (· == 4)).headD 5 ≠ 1 ∧ (x.dropWhile (· == 4)).headD 5 ≠ 2) →
      move (x,a,w) = (y,c,v) → F y c v b → F x a w (b+1)) →
    (∀ b, F [] true [false,false,false,true,false,true,false,false,false,true,false,true,true,false,false,true] b → F [] true [true] b) ∧
    (∀ b, F [9,4,4,9,14,4] false [true,false,false,false,false,false,false,false,false,false,false,true,false,true,true,true,true,false,false,false,false,false,false,false,false,false,false,false,true] b →
      F [20,4,9,4,4,9,14,4] false [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true] b) := by
  intro off slide sub plain move F down step
  constructor
  · apply walkBefore move F down step 21
    all_goals unfold move plain slide sub off; decide +kernel
  · apply walkBefore move F down step 17
    all_goals unfold move plain slide sub off; decide +kernel

-- Seed at the first length-32 overflow. The length-29 overflow consumes
-- one bit and creates the particular lower marker at distance five.
set_option maxHeartbeats 1800000 in
theorem atBlank (Z : List ℕ → ℕ → ℕ → List ℕ → Prop)
    (nil : ∀ t, Z [] 0 0 t) (cons : ∀ i x n u t, Z x n u t → Z ((5*i+4)::x) (2^i*(2*n+1)) (2^i*(2*u)) t)
    (inv : ∀ x n t, Z x n 0 t → (x = [] ∧ n = 0) ∨
        ∃ j y q, x = (5*j+4)::y ∧ n = 2^j*(2*q+1) ∧ Z y q 0 t)
    (V : List Bool → ℕ) (raw : ∀ w, V w = w.foldr (fun b v => 2*v+b.toNat) 0)
    (power : ∀ k, V (List.replicate k false ++ [true]) = 2^k)
    (F : List ℕ → Bool → List Bool → ℕ → Prop) (down : ∀ x a w b, F x a w (b+1) → F x a w b)
    (early : (∀ b, F [] true [false,false,false,true,false,true,false,false,false,true,false,true,true,false,false,true] b → F [] true [true] b) ∧
    (∀ b, F [9,4,4,9,14,4] false [true,false,false,false,false,false,false,false,false,false,false,true,false,true,true,true,true,false,false,false,false,false,false,false,false,false,false,false,true] b →
      F [20,4,9,4,4,9,14,4] false [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true] b))
    (toTop : ∀ (x : List ℕ) (a : Bool) (w : List Bool) (n k N : ℕ),
      Z x n 0 [] → w.length=k → V w < 2^k → N+V w=n+2^k →
      ∃ i t q, N = 2^i*(2*q+1) ∧ Z t q 0 [] ∧
        ∀ b, F ((5*i+(if a then 5 else 3))::t) (!a)
          (List.replicate (if a then k-1 else k) false ++ [true]) b → F x a w (b+1))
    (shift : ∀ j (t : List ℕ) (w : List Bool), V w + 2^j ≤ 2^w.length →
      ∃ z : List Bool, z.length = w.length+2+(5*j+j%2)/2 ∧
        V z = (4*V w+4*2^j-1)*2^((5*j+j%2)/2) ∧
        ∀ b, F (if j%2=0 then t else if t.isEmpty then [] else (t.headD 0-1)::t.tail)
          (if j%2=0 then false else true) z b → F ((5*j+3)::t) true w (b+1))
    (A : ℕ → ℕ → ℕ → ℕ → Prop) (start : A 32 2281639315 0 0)
    (run : ∀ b, ∀ x (w : List Bool) n k N, Z x n 0 [] → A k N 0 0 → w.length = k →
      V w < 2^k → N+V w=n+2^k → N ≤ 2^k → F x false w b) :
    ∀ b, F [] true [true] b := by
  intro b
  let w : List Bool := [false,false,false,true,false,true,false,false,false,true,false,true,true,false,false,true]
  have vw : V w = 39464 := by rw [raw]; decide
  obtain ⟨i,t,q,eq,g,back⟩ :=
    toTop [] true w 0 16 26072 (nil []) rfl (by rw [vw]; decide) (by rw [vw]; decide)
  have iz : 2^3*(2*1629+1) = 2^i*(2*q+1) := eq
  obtain ⟨e,f⟩ := splitUnique iz
  subst i; subst q
  have reg : Z [9,4,4,9,14,4] 814 0 [] :=
    cons 1 _ 203 0 [] (cons 0 _ 101 0 [] (cons 0 _ 50 0 [] (cons 1 _ 12 0 [] (cons 2 _ 1 0 [] (cons 0 _ 0 0 [] (nil []))))))
  have init : Z [4,9,4,4,9,14,4] 1629 0 [] := cons 0 _ 814 0 [] reg
  have t0 := uniqueRegular Z inv g init
  subst t
  apply early.1
  apply down
  apply back
  apply early.2
  let v : List Bool := [true,false,false,false,false,false,false,false,false,false,false,true,false,true,true,true,true,false,false,false,false,false,false,false,false,false,false,false,true]
  have vv : V v = 268560385 := by rw [raw]; decide
  obtain ⟨j,s,y,ej,h,go⟩ :=
    toTop _ false v 814 29 268311341 reg rfl (by rw [vv]; decide) (by rw [vv]; decide)
  have jz : 2^0*(2*134155670+1) = 2^j*(2*y+1) := ej
  obtain ⟨l,r⟩ := splitUnique jz
  subst j; subst y
  apply down
  apply go
  obtain ⟨z,lz,vz,advance⟩ :=
    shift 0 s (List.replicate 29 false ++ [true]) (by rw [power]; decide)
  rw [power] at vz
  apply down
  apply advance
  exact run b s z 134155670 32 2281639315 h start lz
    (by rw [vz]; decide) (by rw [vz]; decide) (by decide)

set_option maxHeartbeats 2300000 in
set_option maxRecDepth 5000 in
theorem orbit (small : H1) (frequent : H2) :
  let off := fun (i : ℕ) => List.replicate i false
  let slide := fun (h : ℕ) (t : List ℕ) (a : Bool) (w : List Bool) =>
    (List.replicate (h%2) 0 ++ t, if h=2 then true else false,
      if h=2 then a::w else off (h/2-2) ++ true::a::w)
  let sub := fun (n : ℕ) (x : List ℕ) => if x.isEmpty then [] else (x.headD 0 - n)::x.tail
  let plain := fun (s j : ℕ) (t : List ℕ) (v : List Bool) (a b : Bool) =>
    ((if b then s+4 else if a then s+5 else s+3)::t, if b then a else !a,
      if b then off j ++ true::v else if a then off (j-1) ++ [true] else off j ++ [true])
  let move := fun (z : List ℕ × Bool × List Bool) =>
    let i := (z.1.takeWhile (· == 4)).length
    let x := z.1.dropWhile (· == 4)
    let a := z.2.1
    let w := z.2.2
    let j := (w.takeWhile id).length
    let y := w.dropWhile id
    if x.headD 5 = 0 then slide (5*i+2) (sub 1 x.tail) a w
    else if x.headD 5 = 3 then slide (5*i+4) x.tail a w
    else plain (5*i) j (sub 5 x) y.tail a (!y.isEmpty)
  ∀ n : ℕ, let x := (move^[n] ([],true,[true])).1.dropWhile (· == 4)
    x.headD 5 ≠ 1 ∧ x.headD 5 ≠ 2 := by
  intro off slide sub plain move
  let F := fun (x : List ℕ) (a : Bool) (w : List Bool) (b : ℕ) =>
    ∀ n < b, let r := (move^[n] (x,a,w)).1.dropWhile (· == 4)
      r.headD 5 ≠ 1 ∧ r.headD 5 ≠ 2
  have base : ∀ x a w, F x a w 0 := fun _ _ _ _ h => (Nat.not_lt_zero _ h).elim
  have down : ∀ x a w b, F x a w (b+1) → F x a w b :=
    fun _ _ _ _ h i hi => h i (Nat.lt_succ_of_lt hi)
  have step : ∀ (x : List ℕ) a w y c v b,
      ((x.dropWhile (· == 4)).headD 5 ≠ 1 ∧ (x.dropWhile (· == 4)).headD 5 ≠ 2) →
      move (x,a,w) = (y,c,v) → F y c v b → F x a w (b+1) := by
    intro x a w y c v b ok e next i hi
    cases i with
    | zero => exact ok
    | succ i =>
      rw [Function.iterate_succ_apply,e]
      exact next i (by omega)
  obtain ⟨Z,nil,mark,cons,inv,cut⟩ := gapCode
  obtain ⟨V,raw,one,offV,carry⟩ := wordCode
  have power (k : ℕ) : V (List.replicate k false ++ [true]) = 2^k := by
    rw [offV,show V [true]=1 by rw [raw]; decide,mul_one]
  obtain ⟨inc,wrap,flag,shift⟩ := gapMoves F down step
  have fill := fillDigits Z cons cut V carry F down inc
  have toTop := overflowDigits Z cut V carry F fill wrap flag
  have trip := shiftDigits Z mark cut V one offV F fill shift
  obtain ⟨A,start,pos,advance⟩ := counterInvariant small frequent
  have run := runDigits Z inv V power F base down toTop trip A pos advance
  have all := atBlank Z nil cons inv V raw power F down (shortSegments F down step)
    toTop trip A start run
  exact fun n => all (n+1) n (Nat.lt_succ_self n)

theorem main : H1 → H2 → OMA.R_bb6_two_unused_counter_R1.H1 := orbit

end OMA.R_bb6_two_unused_counter_R1_H1_R1
