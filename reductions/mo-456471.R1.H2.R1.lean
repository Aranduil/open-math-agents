import OMAReductions.R_mo_456471_R1

-- Reduction mo-456471.R1.H2.R1 of step mo-456471.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_mo_456471_R1_H2_R1

open OMA.S_mo_456471
open Finset Function

/- With two odd entries only a Mersenne divisibility test remains. -/
def H1 : Prop := ∀ x m : ℕ, Odd x → 3 ≤ x → 64 < m →
    x^2 < 2^m → 2^m < (x+1)^2 →
    ∀ j : ℕ, 0 < j → j+2 ≤ m → ¬ (2^m-x^2) ∣ (2^j-1)

/- The two sets of residues use separate halves of the exponent range.
Each half uses only the size of the other. The weight for x = 3
is 2 times 3 times 32768 plus 1, from the certified descent bound. -/
def H2 : Prop := ∀ x k m : ℕ, Odd x → 3 ≤ x → x ≠ 5 → x ≠ 181 →
    64 < m → 3 ≤ k → k < m → x^k < 2^m → 2^m < (x+1)^k →
    (x = 3 → 306 ≤ k) →
    (let w : ℕ := if x = 3 then 196609 else 1
     (2^m)^(2*x)*w ≤ (x^k)^(2*x)*(w+4*x*k)) →
    ∀ l r : ℕ, l+r = k →
    let d := 2^m-x^k
    Disjoint
      {z : ℕ | ∃ L : Finset ℕ, L.card = l ∧ 0 ∈ L ∧
        (∀ i ∈ L, i < m/2 ∧
          2^i ≤ (x+1)^(L.filter (fun j => j < i)).card ∧
          2^i*x^(k-(L.filter (fun j => j < i)).card) < 2^m) ∧
        z = (x^r*(∑ i ∈ L, 2^i*x^(L.filter (fun j => i < j)).card))%d}
      {z : ℕ | ∃ R : Finset ℕ, R.card = r ∧
        (∀ i ∈ R, m/2 ≤ i ∧ i < m ∧
          2^i ≤ (x+1)^(l+(R.filter (fun j => j < i)).card) ∧
          2^i*x^(k-(l+(R.filter (fun j => j < i)).card)) < 2^m) ∧
        z = (d-(∑ i ∈ R, 2^i*x^(R.filter (fun j => i < j)).card)%d)%d}

lemma periodic_set (f : ℕ → ℕ) (n : ℕ) (hn : 0 < n)
    (pos : ∀ a : ℕ, 0 < a → 0 < f a)
    (per : ∃ t : ℕ, 0 < t ∧ f^[t] n = n) :
    ∃ S : Finset ℕ, n ∈ S ∧ (∀ u ∈ S, 0 < u) ∧ S.image f = S ∧
      ∀ u ∈ S, f^[S.card] u = u ∧ ∀ r, 0 < r → r < S.card → f^[r] u ≠ u := by
  classical
  let t := Nat.find per
  obtain ⟨ht,he⟩ := Nat.find_spec per
  change 0 < t at ht
  change f^[t] n = n at he
  have shorter (r : ℕ) (hr : 0 < r) (hl : r < t) (eq : f^[r] n = n) : False :=
    (Nat.find_min per hl) ⟨hr,eq⟩
  let S := (range t).image (fun i => f^[i] n)
  have sep (i j : ℕ) (hij : i < j) (hj : j < t) (eq : f^[i] n = f^[j] n) : False := by
    apply shorter (t-j+i) (by omega) (by omega)
    rw [iterate_add_apply, eq, ← iterate_add_apply, show t-j+j = t by omega,he]
  have size : S.card = t := by
    unfold S
    rw [card_image_of_injOn, card_range]
    intro i hi j hj e
    have h1 := mem_range.mp hi
    have h2 := mem_range.mp hj
    rcases lt_trichotomy i j with h | h | h
    · exact (sep i j h h2 e).elim
    · exact h
    · exact (sep j i h h1 e.symm).elim
  have base : n ∈ S := mem_image.mpr ⟨0,mem_range.mpr ht,rfl⟩
  refine ⟨S,base,?_,?_,?_⟩
  · intro u hu
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    clear * - i pos hn
    induction i with
    | zero => exact hn
    | succ i ih => rw [iterate_succ_apply']; exact pos _ ih
  · apply eq_of_subset_of_card_le
    · intro u hu
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
      rw [← iterate_succ_apply' f]
      have := mem_range.mp hi
      by_cases h : i.succ=t
      · rw [h,he]; exact base
      exact mem_image.mpr ⟨i+1,mem_range.mpr (by omega),rfl⟩
    · apply card_le_card
      intro u hu
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
      cases i with
      | zero =>
        refine mem_image.mpr ⟨f^[t-1] n,mem_image.mpr ⟨t-1,mem_range.mpr (by omega),rfl⟩,?_⟩
        rw [← iterate_succ_apply' f,show (t-1).succ=t by omega,he,iterate_zero_apply]
      | succ i =>
        have := mem_range.mp hi
        exact mem_image.mpr ⟨f^[i] n,mem_image.mpr ⟨i,mem_range.mpr (by omega),rfl⟩,
          (iterate_succ_apply' f i n).symm⟩
  · rw [size]
    intro u hu
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    have := mem_range.mp hi
    constructor
    · rw [← iterate_add_apply,add_comm,iterate_add_apply,he]
    intro r hr hr' eq
    apply shorter r hr hr'
    have e : f^[t-i] (f^[i] n) = n := by
      rw [← iterate_add_apply,show t-i+i=t by omega,he]
    calc
      f^[r] n = f^[r] (f^[t-i] (f^[i] n)) := congrArg _ e.symm
      _ = f^[t-i] (f^[r] (f^[i] n)) := by rw [← iterate_add_apply,add_comm,iterate_add_apply]
      _ = n := by rw [eq,e]

lemma distinct_prefix (f : ℕ → ℕ) (s t : ℕ) (he : f^[t] s = s)
    (hl : ∀ r, 0 < r → r < t → f^[r] s ≠ s) :
    ∀ i j, i < j → j < t → f^[i] s ≠ f^[j] s := by
  intro i j hij hj eq
  apply hl (t-j+i) (by omega) (by omega)
  rw [iterate_add_apply,eq,← iterate_add_apply,show t-j+j=t by omega,he]

lemma cover (f : ℕ → ℕ) (S : Finset ℕ) (s : ℕ) (hs : s ∈ S) (hf : S.image f = S)
    (he : f^[S.card] s = s) (hl : ∀ r, 0 < r → r < S.card → f^[r] s ≠ s) :
    (range S.card).image (fun i => f^[i] s) = S := by
  have h := distinct_prefix f s S.card he hl
  apply eq_of_subset_of_card_le
  · intro v hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    clear * - i hf hs
    induction i with
    | zero => exact hs
    | succ i ih =>
      rw [iterate_succ_apply']
      exact hf ▸ (mem_image_of_mem f ih)
  · rw [card_image_of_injOn,card_range]
    intro i hi j hj e
    rcases lt_trichotomy i j with h' | h' | h'
    · exact False.elim (h i j h' (mem_range.mp hj) e)
    · exact h'
    · exact False.elim (h j i h' (mem_range.mp hi) e.symm)

lemma cycle_data (x : ℕ) (hc : hasNontrivialCycle x) :
    ∃ (A : Finset ℕ) (m : ℕ), (∃ u ∈ A, 1 < u) ∧
      (∀ u ∈ A, Odd u) ∧
      (∏ u ∈ A, (x*u+1)) = 2^m * ∏ u ∈ A, u ∧
      ∀ u ∈ A, (step x)^[A.card+m] u = u ∧
        (∀ r, 0 < r → r < A.card+m → (step x)^[r] u ≠ u) ∧
        ((range (A.card+m)).image (fun i => (step x)^[i] u)).filter Odd = A := by
  obtain ⟨n,hn,ho,per⟩ := hc
  have pos (a : ℕ) (ha : 0 < a) : 0 < step x a := by
    unfold step
    split <;> omega
  obtain ⟨S,hs,hpos,him,hper⟩ := periodic_set (step x) n (by omega) pos per
  let A := S.filter Odd
  let B := S.filter (fun u => ¬ Odd u)
  have size : A.card+B.card = S.card := card_filter_add_card_filter_not Odd
  have split_prod (g : ℕ → ℕ) :
      (∏ u ∈ A, g u) * (∏ u ∈ B, g u) = ∏ u ∈ S, g u :=
    prod_filter_mul_prod_filter_not S Odd g
  have odd_step : (∏ u ∈ A, (x*u+1)) = ∏ u ∈ A, step x u := by
    refine prod_congr rfl ?_
    intro u hu
    simp [step, Nat.odd_iff.mp (mem_filter.mp hu).2]
  have even_step : 2^B.card * (∏ u ∈ B, step x u) = ∏ u ∈ B, u := by
    rw [← prod_const, ← prod_mul_distrib]
    apply prod_congr rfl
    intro u hu
    have h := (mem_filter.mp hu).2
    rw [Nat.odd_iff] at h
    simp only [step, if_pos (show u%2=0 by omega)]
    omega
  have hprod : (∏ u ∈ S, step x u) = ∏ u ∈ S, u := by
    have hinj : Set.InjOn (step x) S := injOn_of_card_image_eq (by rw [him])
    have h := prod_image (f := fun i : ℕ => i) hinj
    rw [him] at h
    exact h.symm
  refine ⟨A,B.card,⟨n,mem_filter.mpr ⟨hs,ho⟩,hn⟩,fun _ hu => (mem_filter.mp hu).2,?_,?_⟩
  · have hB : 0 < ∏ u ∈ B, step x u :=
      prod_pos (fun u hu => pos u (hpos u (mem_filter.mp hu).1))
    apply Nat.mul_right_cancel hB
    rw [odd_step, split_prod, hprod, ← split_prod (fun u => u), ← even_step]
    ring
  · rw [size]
    intro u hu
    have huS := (mem_filter.mp hu).1
    obtain ⟨hr,hmin⟩ := hper u huS
    exact ⟨hr,hmin,congrArg (Finset.filter Odd) (cover (step x) S u huS him hr hmin)⟩

/- Center the multiplier ratio at 2b+1. Using k = 2x and b = x*u
makes consecutive bounds telescope as the odd input u increases by two. -/
lemma centered (b k : ℕ) : ∀ w : ℕ, w+k=2*b+1 → (b+1)^k*w ≤ b^k*(w+2*k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    intro w hw
    have e : w+k = 2*b := by omega
    have low := ih (w+1) (by omega)
    have gap : (b+1)*w*(w+1+2*k) ≤ b*(w+2*(k+1))*(w+1) := by
      calc
        _ ≤ (b+1)*w*(w+1+2*k) + k*(k+1) := Nat.le_add_right _ _
        _ = b*w*(w+1+2*k) + (w+k)*(w+1+k) := by ring
        _ = _ := by rw [e]; ring
    apply Nat.le_of_mul_le_mul_right _ (show 0 < w+1 by omega)
    rw [pow_succ,pow_succ]
    calc
      _ = (b+1)^k*(w+1)*((b+1)*w) := by ring
      _ ≤ b^k*(w+1+2*k)*((b+1)*w) := Nat.mul_le_mul_right _ low
      _ = b^k*((b+1)*w*(w+1+2*k)) := by ring
      _ ≤ b^k*(b*(w+2*(k+1))*(w+1)) := Nat.mul_le_mul_left _ gap
      _ = _ := by ring

lemma centered_le (b k w : ℕ) (hw : w+k ≤ 2*b+1) :
    (b+1)^k*w ≤ b^k*(w+2*k) := by
  let d := 2*b+1-(w+k)
  have h := centered b k (w+d) (by unfold d; omega)
  have he := Nat.mul_le_mul_right d (Nat.pow_le_pow_left (show b ≤ b+1 by omega) k)
  rw [mul_add ((b+1)^k), show w+d+2*k=w+2*k+d by omega, mul_add (b^k)] at h
  omega

lemma telescope (x : ℕ) (A : Finset ℕ) (ho : ∀ u ∈ A, Odd u) :
    ∀ w : ℕ, 0 < w → (∀ u ∈ A, w+2*x ≤ 2*x*u+1) →
      (∏ u ∈ A, (x*u+1))^(2*x)*w ≤
        (∏ u ∈ A, x*u)^(2*x)*(w+4*x*A.card) := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    intro w hw h
    by_cases hA : A.Nonempty
    · let v := A.min' hA
      have hv : v ∈ A := min'_mem A hA
      let B := A.erase v
      have hB (u : ℕ) (hu : u ∈ B) : v+2 ≤ u := by
        obtain ⟨hne,hu⟩ := mem_erase.mp hu
        have hl : v ≤ u := min'_le A u hu
        have := Nat.odd_iff.mp (ho u hu)
        have := Nat.odd_iff.mp (ho v hv)
        omega
      have step1 : (x*v+1)^(2*x)*w ≤ (x*v)^(2*x)*(w+4*x) := by
        have e : w+2*x ≤ 2*(x*v)+1 := by rw [← mul_assoc]; exact h v hv
        simpa only [show 2*(2*x)=4*x by ring] using centered_le (x*v) (2*x) w e
      have step2 := ih B (erase_ssubset hv) (fun u hu => ho u (mem_erase.mp hu).2)
        (w+4*x) (by omega) (fun u hu => by
          have e := Nat.mul_le_mul_left (2*x) (hB u hu)
          rw [mul_add, mul_comm (2*x) 2] at e
          have := h v hv
          omega)
      have ha : B.card+1 = A.card := card_erase_add_one hv
      rw [← prod_erase_mul A (fun u => x*u+1) hv, ← prod_erase_mul A (fun u => x*u) hv,
          mul_pow, mul_pow (∏ u ∈ B, x*u), ← ha]
      calc
        _ = (∏ u ∈ B, (x*u+1))^(2*x)*((x*v+1)^(2*x)*w) := by rw [mul_assoc]
        _ ≤ (∏ u ∈ B, (x*u+1))^(2*x)*((x*v)^(2*x)*(w+4*x)) := Nat.mul_le_mul_left _ step1
        _ = (∏ u ∈ B, (x*u+1))^(2*x)*(w+4*x)*(x*v)^(2*x) := by ring
        _ ≤ (∏ u ∈ B, x*u)^(2*x)*(w+4*x+4*x*B.card)*(x*v)^(2*x) := Nat.mul_le_mul_right _ step2
        _ = _ := by ring
    · simp [not_nonempty_iff_eq_empty.mp hA]

lemma band (x m : ℕ) (hx : 0 < x) (A : Finset ℕ) (hn : ∃ u ∈ A, 1 < u)
    (ho : ∀ u ∈ A, Odd u) (he : (∏ u ∈ A, (x*u+1)) = 2^m * ∏ u ∈ A, u) :
    x^A.card < 2^m ∧ 2^m < (x+1)^A.card ∧
    ∀ w : ℕ, 0 < w → (∀ u ∈ A, w+2*x ≤ 2*x*u+1) →
      (2^m)^(2*x)*w ≤ (x^A.card)^(2*x)*(w+4*x*A.card) := by
  obtain ⟨v,hv,hv1⟩ := hn
  have pos (u : ℕ) (hu : u ∈ A) : 0 < u := by
    have := Nat.odd_iff.mp (ho u hu)
    omega
  have mult (y : ℕ) : (∏ u ∈ A, y*u) = y^A.card * ∏ u ∈ A, u := by
    rw [prod_mul_distrib, prod_const]
  refine ⟨?_,?_,?_⟩
  · apply Nat.lt_of_mul_lt_mul_right (a := ∏ u ∈ A, u)
    rw [← he, ← mult]
    exact prod_lt_prod (fun u hu => Nat.mul_pos hx (pos u hu)) (fun _ _ => by omega)
      ⟨v,hv,by omega⟩
  · apply Nat.lt_of_mul_lt_mul_right (a := ∏ u ∈ A, u)
    rw [← he, ← mult]
    exact prod_lt_prod (fun _ _ => by omega) (fun u hu => by have := pos u hu; nlinarith)
      ⟨v,hv,by nlinarith⟩
  · intro w hw hl
    have h := telescope x A ho w hw hl
    rw [he, mult, mul_pow, mul_pow (x^A.card), mul_right_comm, mul_right_comm _ _ (w+4*x*A.card)] at h
    exact Nat.le_of_mul_le_mul_right h (pow_pos (prod_pos pos) _)

lemma error_bound (x s : ℕ) (A : Finset ℕ) (hl : ∀ u ∈ A, s ≤ u) :
    (x*s+1)*(∏ u ∈ A, (x*u+1)) ≤
    (x*s+1)*(∏ u ∈ A, x*u) + A.card*(∏ u ∈ A, (x*u+1)) := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert v A hv ih =>
    have hs := Nat.mul_le_mul_left x (hl v (mem_insert_self _ _))
    have hp := ih (fun u hu => hl u (mem_insert_of_mem hu))
    rw [prod_insert hv,prod_insert hv,card_insert_of_notMem hv]
    let p := ∏ u ∈ A, (x*u+1)
    let q := ∏ u ∈ A, x*u
    change (x*s+1)*((x*v+1)*p) ≤ (x*s+1)*(x*v*q) + (A.card+1)*((x*v+1)*p)
    calc
      _ = x*v*((x*s+1)*p) + (x*s+1)*p := by ring
      _ ≤ x*v*((x*s+1)*q+A.card*p) + (x*v+1)*p :=
        Nat.add_le_add (Nat.mul_le_mul_left _ hp)
          (Nat.mul_le_mul_right _ (Nat.add_le_add_right hs _))
      _ ≤ _ := by nlinarith [Nat.zero_le (A.card*p)]

lemma min_bound (x m s : ℕ) (A : Finset ℕ) (ho : ∀ u ∈ A, Odd u)
    (he : (∏ u ∈ A, (x*u+1)) = 2^m * ∏ u ∈ A, u) (hl : ∀ u ∈ A, s ≤ u) :
    (x*s+1)*(2^m-x^A.card) ≤ A.card*2^m := by
  have hp : 0 < ∏ u ∈ A, u := prod_pos (fun u hu => by
    have := Nat.odd_iff.mp (ho u hu)
    omega)
  have h := error_bound x s A hl
  rw [he,prod_mul_distrib,prod_const,← mul_assoc,← mul_assoc,← mul_assoc,← add_mul] at h
  have := Nat.le_of_mul_le_mul_right h hp
  rw [Nat.mul_sub]
  omega

lemma no_one : ¬ hasNontrivialCycle 1 := by
  rintro ⟨n,hn,ho,t,ht,he⟩
  have pair (u : ℕ) : step 1 (step 1 u) ≤ u := by
    unfold step
    simp only [one_mul]
    split_ifs <;> omega
  have strict : step 1 (step 1 n) < n := by
    have := Nat.odd_iff.mp ho
    unfold step
    simp only [one_mul]
    split_ifs <;> omega
  have h (i : ℕ) : (step 1)^[2*(i+1)] n < n := by
    induction i with
    | zero => exact strict
    | succ i ih =>
      rw [show 2*(i.succ+1) = 2+2*(i+1) by omega,iterate_add_apply]
      exact lt_of_le_of_lt (pair _) ih
  have := h (t-1)
  rw [show 2*(t-1+1) = t+t by omega,iterate_add_apply,he,he] at this
  exact (lt_irrefl n) this

/- Here k counts odd steps, m counts halvings, and s is the least
odd entry in the shortest period. The linear bound controls small
starters. The higher power bound localizes 2^m relative to x^k. -/
lemma necessary (x : ℕ) (hx : Odd x) (hc : hasNontrivialCycle x) :
    ∃ s k m : ℕ, 3 ≤ x ∧ 0 < s ∧ Odd s ∧ 2 ≤ k ∧ k < m ∧
      x^k < 2^m ∧ 2^m < (x+1)^k ∧
      (x*s+1)*(2^m-x^k) ≤ k*2^m ∧
      (2^m)^(2*x)*(2*x*(s-1)+1) ≤ (x^k)^(2*x)*(2*x*(s-1)+1+4*x*k) ∧
      (step x)^[k+m] s = s ∧ (∀ r, 0 < r → r < k+m → (step x)^[r] s ≠ s) ∧
      (((range (k+m)).image (fun i => (step x)^[i] s)).filter Odd).card = k ∧
      ∀ i < k+m, Odd ((step x)^[i] s) → s ≤ (step x)^[i] s := by
  obtain ⟨A,m,hn,ho,he,hper⟩ := cycle_data x hc
  have hx2 := Nat.odd_iff.mp hx
  have hx0 : 0 < x := by omega
  obtain ⟨ha,hb,hc'⟩ := band x m hx0 A hn ho he
  have hp : 0 < A.card := card_pos.mpr ⟨hn.choose, hn.choose_spec.1⟩
  have h3 : 3 ≤ x := by
    by_contra! hh
    have heq : x = 1 := by omega
    exact no_one (heq ▸ hc)
  have hkm : A.card < m := by
    by_contra! h
    exact ha.not_ge ((Nat.pow_le_pow_right (by decide : 0 < 2) h).trans
      (Nat.pow_le_pow_left (by omega : 2 ≤ x) _))
  have htwo : 2 ≤ A.card := by
    by_contra! h
    rw [show A.card=1 by omega,pow_one] at ha hb
    omega
  let s := A.min' (card_pos.mp hp)
  have hs : s ∈ A := min'_mem A _
  have hlow : ∀ u ∈ A, s ≤ u := fun u hu => min'_le A u hu
  have hs' := Nat.odd_iff.mp (ho s hs)
  obtain ⟨hret,hmin,hcov⟩ := hper s hs
  have low (i : ℕ) (hi : i < A.card+m) (ho' : Odd ((step x)^[i] s)) :
      s ≤ (step x)^[i] s := by
    apply hlow
    rw [← hcov]
    exact mem_filter.mpr ⟨mem_image.mpr ⟨i,mem_range.mpr hi,rfl⟩,ho'⟩
  refine ⟨s,A.card,m,h3,by omega,ho s hs,htwo,hkm,ha,hb,min_bound x m s A ho he hlow,
    hc' _ (by omega) ?_,hret,hmin,congrArg Finset.card hcov,low⟩
  intro u hu
  have h := Nat.mul_le_mul_left (2*x) (show s-1+1 ≤ u by have := hlow u hu; omega)
  rw [mul_add,mul_one] at h
  omega

/- For a given number m of halvings and k of odd steps, the multiplier
lies strictly between two consecutive k-th root boundaries. Check the
floor root, then test only odd starters up to the product bound. -/
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
lemma short (x s k m : ℕ) (hx : Odd x) (h5 : x ≠ 5) (h181 : x ≠ 181)
    (h3 : 3 < x) (hs' : Odd s) (hk : 2 ≤ k) (hm : k < m)
    (ha : x^k < 2^m) (hb : 2^m < (x+1)^k)
    (hd : (x*s+1)*(2^m-x^k) ≤ k*2^m)
    (hc : (2^m)^(2*x)*(2*x*(s-1)+1) ≤ (x^k)^(2*x)*(2*x*(s-1)+1+4*x*k))
    (he : (step x)^[k+m] s = s)
    (hl : ∀ r, 0 < r → r < k+m → (step x)^[r] s ≠ s) : 64 < m := by
  let allBelow (p : ℕ → Bool) : ℕ → Bool :=
    Nat.rec (motive := fun _ => Bool) true (fun i b => b && p i)
  let run (y a : ℕ) : ℕ → ℕ → Bool := Nat.rec (motive := fun _ => ℕ → Bool)
    (fun u => decide (u ≠ a)) (fun _ prev u => if u = a then true else prev (step y u))
  let root (i j : ℕ) : ℕ := Nat.rec (motive := fun _ => ℕ) 1 (fun r z =>
    if (2*z+1)^i ≤ 2^(j%i+(r+1)*i) then 2*z+1 else 2*z) (j/i)
  let trial (i j y a : ℕ) :=
    if y ≤ 31 ∧ (y^i)^(2*y)*(2*y*(a-1)+1+4*y*i) < (2^j)^(2*y)*(2*y*(a-1)+1)
    then true else run y a (i+j-1) (step y a)
  let pair (i j : ℕ) :=
    let y := root i j
    decide (y^i ≤ 2^j ∧ 2^j < (y+1)^i) &&
    (if y%2=1 ∧ y ≠ 5 ∧ y ≠ 181 ∧ 3 < y ∧ y^i < 2^j then
      allBelow (fun r => trial i j y (2*r+1)) ((i*2^j/(y*(2^j-y^i))+1)/2)
    else true)
  let row (j : ℕ) := allBelow (fun i => pair (i+2) j) (j-2)

  have doneBelow (p : ℕ → Bool) (n : ℕ) (h : allBelow p n = true) :
      ∀ i < n, p i = true := by
    induction n with
    | zero => simp
    | succ n ih =>
      change (allBelow p n && p n) = true at h
      rw [Bool.and_eq_true] at h
      intro i hi
      by_cases e : i=n
      · rw [e]; exact h.2
      exact ih h.1 i (by omega)
  have safe (t u : ℕ) (good : run x s t u = true)
      (last : (step x)^[t] u = s) (no : ∀ i < t, (step x)^[i] u ≠ s) : False := by
    induction t generalizing u with
    | zero =>
      change decide (u ≠ s) = true at good
      exact of_decide_eq_true good last
    | succ t ih =>
      have hu : u ≠ s := no 0 (by omega)
      change (if u=s then true else run x s t (step x u)) = true at good
      rw [if_neg hu] at good
      exact ih (step x u) good last (fun i hi => no (i+1) (by omega))
  by_contra! hsmall
  have hr : row m = true := by
    exact doneBelow row 65 (by decide +kernel) m (by omega)
  have hp := doneBelow _ _ hr (k-2) (by omega)
  rw [show k-2+2=k by omega] at hp
  simp only [pair,Bool.and_eq_true,decide_eq_true_eq] at hp
  have eq : root k m = x := by
    rcases lt_trichotomy (root k m) x with h | h | h
    · exact False.elim (hp.1.2.not_ge ((Nat.pow_le_pow_left h k).trans ha.le))
    · exact h
    · exact False.elim (hb.not_ge ((Nat.pow_le_pow_left h k).trans hp.1.1))
  rw [eq,if_pos ⟨Nat.odd_iff.mp hx,h5,h181,h3,ha⟩] at hp
  have bound : s ≤ k*2^m/(x*(2^m-x^k)) := by
    apply (Nat.le_div_iff_mul_le (Nat.mul_pos (by omega : 0 < x) (Nat.sub_pos_of_lt ha))).mpr
    calc
      _ = (x*s)*(2^m-x^k) := by ring
      _ ≤ (x*s+1)*(2^m-x^k) := Nat.mul_le_mul_right _ (by omega)
      _ ≤ _ := hd
  have := Nat.odd_iff.mp hs'
  have ht := doneBelow _ _ hp.2 (s/2) (by omega)
  rw [show 2*(s/2)+1=s by omega] at ht
  unfold trial at ht
  rw [if_neg (fun h => hc.not_gt h.2)] at ht
  apply safe _ _ ht
  · rw [← iterate_succ_apply,show (k+m-1).succ = k+m by omega,he]
  · intro i hi
    exact hl (i+1) (by omega) (by omega)

/- A small uniform lower bound on the least odd element makes the
power gap estimate sharper at the ordinary Collatz multiplier. -/
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
lemma descent_three (s t : ℕ) (ht : 3 < t) (hs : Odd s)
    (he : (step 3)^[t] s = s) (hl : ∀ r, 0 < r → r < t → (step 3)^[r] s ≠ s)
    (low : ∀ i < t, Odd ((step 3)^[i] s) → s ≤ (step 3)^[i] s) :
    32769 ≤ s := by
  have h : ∀ i, Odd ((step 3)^[i] s) → s ≤ (step 3)^[i] s := by
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      by_cases hi : i < t
      · exact low i hi
      rw [show i = i-t+t by omega, iterate_add_apply, he]
      exact ih (i-t) (by omega)
  have ne : s ≠ 1 := by
    intro e
    subst s
    exact hl 3 (by decide) ht rfl
  let down (a : ℕ) : ℕ → ℕ → Bool := Nat.rec (motive := fun _ => ℕ → Bool)
    (fun _ => false)
    (fun _ prev u => if u < a ∧ u%2 = 1 then true else prev (step 3 u))
  let allDown (start : ℕ) : ℕ → Bool := Nat.rec (motive := fun _ => Bool) true
    (fun i b => b && down (2*(start+i)+3) 175 (2*(start+i)+3))
  have each (start j : ℕ) (hj : allDown start j = true) : ∀ i < j, down (2*(start+i)+3) 175 (2*(start+i)+3) = true := by
    induction j with
    | zero => simp
    | succ j ih =>
      change (allDown start j && down (2*(start+j)+3) 175 (2*(start+j)+3)) = true at hj
      rw [Bool.and_eq_true] at hj
      intro i hi
      by_cases e : i=j
      · rw [e]; exact hj.2
      exact ih hj.1 i (by omega)
  have never (k i : ℕ) : down s k ((step 3)^[i] s) = false := by
    induction k generalizing i with
    | zero => rfl
    | succ k ih =>
      let u := (step 3)^[i] s
      change (if u<s ∧ u%2=1 then true else down s k (step 3 u)) = false
      rw [if_neg (fun e => e.1.not_ge (h i (Nat.odd_iff.mpr e.2)))]
      simpa only [iterate_succ_apply'] using ih (i+1)
  by_contra! hsmall
  have := Nat.odd_iff.mp hs
  have finish (a : ℕ) (hcheck : allDown a 2048 = true)
      (lo : a ≤ (s-3)/2) (hi : (s-3)/2 < a+2048) : False := by
    have ht' := each a 2048 hcheck ((s-3)/2-a) (by omega)
    rw [show 2*(a+((s-3)/2-a))+3=s by omega] at ht'
    exact Bool.noConfusion ((never 175 0).symm.trans ht')
  by_cases h0 : (s-3)/2 < 2048
  · exact finish 0 (by decide +kernel) (by omega) (by omega)
  by_cases h1 : (s-3)/2 < 4096
  · exact finish 2048 (by decide +kernel) (by omega) (by omega)
  by_cases h2 : (s-3)/2 < 6144
  · exact finish 4096 (by decide +kernel) (by omega) (by omega)
  by_cases h3 : (s-3)/2 < 8192
  · exact finish 6144 (by decide +kernel) (by omega) (by omega)
  by_cases h4 : (s-3)/2 < 10240
  · exact finish 8192 (by decide +kernel) (by omega) (by omega)
  by_cases h5 : (s-3)/2 < 12288
  · exact finish 10240 (by decide +kernel) (by omega) (by omega)
  by_cases h6 : (s-3)/2 < 14336
  · exact finish 12288 (by decide +kernel) (by omega) (by omega)
  exact finish 14336 (by decide +kernel) (by omega) (by omega)

set_option maxRecDepth 4000 in
lemma long_three (k m : ℕ) (hk : 2 ≤ k) (ha : 3^k < 2^m)
    (hc : (2^m)^6*196609 ≤ (3^k)^6*(196609+12*k)) : 306 ≤ k := by
  let test (i : ℕ) :=
    let a := i*158496/100000
    decide (2^a ≤ 3^i ∧ (3^i)^6*(196609+12*i) < (2^(a+1))^6*196609)
  let run : ℕ → Bool := Nat.rec (motive := fun _ => Bool) true (fun i b => b && test (i+1))
  have good (n : ℕ) (hr : run n = true) : ∀ i, 1 ≤ i → i ≤ n → test i = true := by
    induction n with
    | zero => intros; omega
    | succ n ih =>
      change (run n && test (n+1)) = true at hr
      rw [Bool.and_eq_true] at hr
      intro i hi hn
      by_cases h : i=n+1
      · rw [h]; exact hr.2
      exact ih hr.1 i hi (by omega)
  by_contra! h
  have ht := good 305 (by decide +kernel) k (by omega) (by omega)
  simp only [test, decide_eq_true_eq] at ht
  have hlt := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (ht.1.trans_lt ha)
  have le := Nat.pow_le_pow_right (by decide : 0<2)
    (show k*158496/100000+1 ≤ m by omega)
  exact ht.2.not_ge ((Nat.mul_le_mul_right 196609 (Nat.pow_le_pow_left le 6)).trans hc)

lemma reduce_weight (u v a w z : ℕ) (h : u*w ≤ v*(w+a)) (hz : z ≤ w) (hw : 0 < w) :
    u*z ≤ v*(z+a) := by
  apply Nat.le_of_mul_le_mul_right _ hw
  calc
    u*z*w = u*w*z := by ring
    _ ≤ v*(w+a)*z := Nat.mul_le_mul_right _ h
    _ = v*(w*z+a*z) := by ring
    _ ≤ v*(w*z+a*w) := Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ hz) _)
    _ = _ := by ring

/- P records how many halvings preceded each odd step. Appending an
odd step multiplies the previous constant by x and adds 2^b. -/
lemma append_const (x b : ℕ) (P : Finset ℕ) (hb : ∀ i ∈ P, i < b) :
    (∑ i ∈ insert b P, 2^i*x^(Finset.filter (fun j => i < j) (insert b P)).card) =
      2^b + x * ∑ i ∈ P, 2^i*x^(Finset.filter (fun j => i < j) P).card := by
  have hn : b ∉ P := fun h => lt_irrefl _ (hb b h)
  have hempty : (insert b P).filter (fun j => b < j) = ∅ := by
    ext i
    simp only [mem_filter,mem_insert,notMem_empty,iff_false]
    rintro ⟨h,e⟩
    rcases h with h | h
    · omega
    · have := hb i h
      omega
  rw [sum_insert hn,hempty,card_empty,pow_zero,mul_one,mul_sum]
  congr 1
  refine sum_congr rfl ?_
  intro i hi
  have hnot : b ∉ P.filter (fun j => i < j) := fun h => hn (mem_filter.mp h).1
  rw [filter_insert, if_pos (hb i hi),card_insert_of_notMem hnot,pow_succ]
  ring

lemma append_bound (x b : ℕ) (P : Finset ℕ) (hb : ∀ i ∈ P, i < b)
    (h : ∀ i ∈ P, 2^i ≤ (x+1)^(P.filter (fun j => j < i)).card)
    (hm : 2^b ≤ (x+1)^P.card) :
    ∀ i ∈ insert b P, 2^i ≤ (x+1)^((insert b P).filter (fun j => j < i)).card := by
  intro i hi
  rcases mem_insert.mp hi with rfl | hmem
  · rw [filter_insert, if_neg (lt_irrefl _),filter_eq_self.mpr hb]
    exact hm
  · rw [filter_insert, if_neg (not_lt.mpr (hb i hmem).le)]
    exact h i hmem

/- The suffix following the indicated odd step must still return to
the minimum. Every odd step adds a strictly positive constant. -/
lemma append_tail (x s b u : ℕ) (P : Finset ℕ) (hb : ∀ i ∈ P, i < b)
    (low : s ≤ u)
    (h : ∀ i ∈ P, 2^i*x^(P.card-(P.filter (fun j => j < i)).card)*s < 2^b*u) :
    ∀ i ∈ insert b P,
      2^i*x^((insert b P).card-((insert b P).filter (fun j => j < i)).card)*s <
        2^b*(x*u+1) := by
  have hn : b ∉ P := fun h => lt_irrefl _ (hb b h)
  rw [card_insert_of_notMem hn]
  intro i hi
  rcases mem_insert.mp hi with rfl | hmem
  · rw [filter_insert,if_neg (lt_irrefl _),filter_eq_self.mpr hb,
        show P.card+1-P.card=1 by omega,pow_one,mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left (by exact Nat.lt_succ_of_le (Nat.mul_le_mul_left x low))
      (by positivity)
  · have hle : (P.filter (fun j => j < i)).card ≤ P.card := card_le_card (filter_subset _ _)
    rw [filter_insert, if_neg (not_lt.mpr (hb i hmem).le),
        show P.card+1-(P.filter (fun j => j < i)).card =
           P.card-(P.filter (fun j => j < i)).card+1 by omega,pow_succ]
    calc
      _ = x*(2^i*x^(P.card-(P.filter (fun j => j < i)).card)*s) := by ring
      _ ≤ x*(2^b*u) := Nat.mul_le_mul_left _ (h i hmem).le
      _ < _ := by rw [mul_add,mul_one,show x*(2^b*u)=2^b*(x*u) by ring]; exact Nat.lt_add_of_pos_right (by positivity)

set_option maxHeartbeats 800000 in
lemma encode (x s : ℕ) (hx : Odd x) (hs : 0 < s) (hs' : Odd s) (t : ℕ)
    (sep : ∀ i j, i < j → j < t → (step x)^[i] s ≠ (step x)^[j] s)
    (low : ∀ i < t, Odd ((step x)^[i] s) → s ≤ (step x)^[i] s) :
    ∃ (P : Finset ℕ) (b : ℕ), P.card+b = t ∧
      P.card = (((range t).image (fun i => (step x)^[i] s)).filter Odd).card ∧
      (0 < t → 0 ∈ P) ∧
      (∀ i ∈ P, i ≤ b ∧ (Odd ((step x)^[t] s) → i < b)) ∧
      (∀ i ∈ P, 2^i ≤ (x+1)^(P.filter (fun j => j < i)).card) ∧
      (∀ i ∈ P, 2^i*x^(P.card-(P.filter (fun j => j < i)).card)*s < 2^b*(step x)^[t] s) ∧
      2^b * (step x)^[t] s ≤ (x+1)^P.card*s ∧
      2^b * (step x)^[t] s =
        x^P.card*s + ∑ i ∈ P, 2^i*x^(P.filter (fun j => i < j)).card := by
  induction t with
  | zero => exact ⟨∅,0,by simp⟩
  | succ t ih =>
    obtain ⟨P,b,len,sz,first,last,pref,tail,upper,eq⟩ :=
      ih (fun i j h h' => sep i j h (by omega)) (fun i h => low i (by omega))
    let u := (step x)^[t] s
    change 2^b*u ≤ _ at upper
    change 2^b*u = _ at eq
    let T := (range t).image (fun i => (step x)^[i] s)
    have hnew : u ∉ T.filter Odd := by
      intro h
      obtain ⟨i,hi,hiu⟩ := mem_image.mp (mem_filter.mp h).1
      exact sep i t (mem_range.mp hi) (by omega) hiu
    rw [range_add_one,image_insert,filter_insert,iterate_succ_apply']
    by_cases hu : Odd u
    · have top : ∀ i ∈ P, i < b := fun i hi => (last i hi).2 hu
      have hn : b ∉ P := fun h => lt_irrefl _ (top b h)
      have bound : 2^b ≤ (x+1)^P.card := Nat.le_of_mul_le_mul_right
        ((Nat.mul_le_mul_left _ (low t (by omega) hu)).trans upper) hs
      have st : step x u = x*u+1 := by simp [step,Nat.odd_iff.mp hu]
      have ne : ¬ Odd (step x u) := by
        rw [st,Nat.odd_iff,Nat.add_mod,Nat.mul_mod,Nat.odd_iff.mp hx,Nat.odd_iff.mp hu]
        decide
      refine ⟨insert b P,b,?_,?_,?_,?_,append_bound x b P top pref bound,?_,?_,?_⟩
      · rw [card_insert_of_notMem hn]
        omega
      · rw [if_pos hu,card_insert_of_notMem hnew,card_insert_of_notMem hn,sz]
      · intro _
        by_cases ht : t=0
        · exact mem_insert.mpr (Or.inl (by omega))
        exact mem_insert.mpr (Or.inr (first (by omega)))
      · intro i hi
        refine ⟨?_,fun h => (ne h).elim⟩
        rcases mem_insert.mp hi with rfl | h
        · exact le_rfl
        · exact (top i h).le
      · rw [show step x ((step x)^[t] s) = x*u+1 from st]
        exact append_tail x s b u P top (low t (by omega) hu) tail
      · rw [card_insert_of_notMem hn,pow_succ]
        change 2^b * step x u ≤ _
        rw [st]
        have hpos : 1 ≤ u := by have := Nat.odd_iff.mp hu; omega
        calc
          _ ≤ 2^b*((x+1)*u) := Nat.mul_le_mul_left _ (by nlinarith)
          _ = (x+1)*(2^b*u) := by ring
          _ ≤ (x+1)*((x+1)^P.card*s) := Nat.mul_le_mul_left _ upper
          _ = _ := by ring
      · rw [card_insert_of_notMem hn,pow_succ,append_const x b P top]
        change 2^b * step x u = _
        rw [st]
        linear_combination x * eq
    · have ht : 0 < t := by
        by_contra! h
        have e : u = s := by unfold u; rw [show t = 0 by omega]; rfl
        exact hu (e.symm ▸ hs')
      have st : 2 * step x u = u := by
        rw [Nat.odd_iff] at hu
        simp only [step,if_pos (show u%2=0 by omega)]
        omega
      have he : 2^(b+1) * step x u = 2^b*u := by rw [pow_succ,mul_assoc,st]
      refine ⟨P,b+1,by omega,?_,fun _ => first ht,?_,pref,?_,he.le.trans upper,he.trans eq⟩
      · rw [if_neg hu]
        exact sz
      · intro i hi
        have := (last i hi).1
        omega
      · intro i hi
        exact lt_of_lt_of_eq (tail i hi) he.symm

lemma two_terms {P : Finset ℕ} (hp : P.card = 2) (h0 : 0 ∈ P)
    (x : ℕ) : ∃ a : ℕ, 0 < a ∧ a ∈ P ∧
    (∑ i ∈ P, 2^i*x^(P.filter (fun j => i < j)).card) = x+2^a := by
  obtain ⟨u,v,hne,h⟩ := card_eq_two.mp hp
  have ex : ∃ a : ℕ, 0 < a ∧ P = {0,a} := by
    rw [h] at h0
    simp only [mem_insert,mem_singleton] at h0
    rcases h0 with rfl | rfl
    · exact ⟨v,by omega,h⟩
    · exact ⟨u,by omega,by rw [h,pair_comm]⟩
  obtain ⟨a,ha,rfl⟩ := ex
  refine ⟨a,ha,by simp,?_⟩
  have h1 : ({0,a} : Finset ℕ).filter (fun j => 0 < j) = {a} := by
    ext i; simp; omega
  have h2 : ({0,a} : Finset ℕ).filter (fun j => a < j) = ∅ := by
    ext i; simp; omega
  rw [sum_insert (show (0:ℕ) ∉ ({a} : Finset ℕ) by simp [ha.ne]),sum_singleton,h1,h2]
  simp

lemma square_gap (x m a : ℕ) (hx : Odd x) (h3 : 3 ≤ x) (hm : 0 < m)
    (ha : 0 < a) (hp : 2^a ≤ x+1) (hlo : x^2 < 2^m) (hhi : 2^m < (x+1)^2)
    (hdiv : 2^m-x^2 ∣ x+2^a) :
    ∃ j : ℕ, 0 < j ∧ j+2 ≤ m ∧ 2^m-x^2 ∣ 2^j-1 := by
  let D := 2^m-x^2
  have oddD : Odd D := by
    have h₁ := Nat.odd_iff.mp (show Odd (x^2) from hx.pow)
    have h₂ := Nat.even_iff.mp ((show Even (2:ℕ) by decide).pow_of_ne_zero hm.ne')
    unfold D
    rw [Nat.odd_iff]
    omega
  have hb : 2^a ≤ x := by
    by_contra! hi
    have hs := Nat.pow_le_pow_left hp 2
    have hv : 2^(a+a) < 2^(m+1) := by
      rw [← mul_two,pow_mul,pow_succ 2 m]
      nlinarith
    have he := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hv
    have ht : 2^m < 2^(a+a) := by
      rw [← mul_two,pow_mul,show 2^a=x+1 by omega]
      exact hhi
    have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp ht
    omega
  have hl : a+a < m := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    rw [← mul_two,pow_mul]
    exact lt_of_le_of_lt (Nat.pow_le_pow_left hb 2) hlo
  have hd1 : D ∣ 2^m+x*2^a := by
    have H : D ∣ D+x*(x+2^a) := dvd_add (dvd_refl _) (dvd_mul_of_dvd_right hdiv _)
    rw [show D+x*(x+2^a) = 2^m+x*2^a by
      rw [mul_add,← add_assoc,← pow_two]; unfold D; omega] at H
    exact H
  have hd2 : D ∣ 2^(a+a)+x*2^a := by
    rw [pow_add,add_comm,← add_mul]
    exact dvd_mul_of_dvd_left hdiv _
  have hsub := Nat.dvd_sub hd1 hd2
  rw [Nat.add_sub_add_right,show 2^m - 2^(a+a) = 2^(a+a)*(2^(m-(a+a))-1) by
    rw [Nat.mul_sub,← pow_add,show a+a+(m-(a+a))=m by omega,mul_one]] at hsub
  exact ⟨m-(a+a),by omega,by omega,
    ((Nat.coprime_two_left.mpr oddD).symm.pow_right _).dvd_of_dvd_mul_left hsub⟩

lemma fold_mod (L R d : ℕ) (hd : 0 < d) (h : d ∣ L+R) :
    L%d = (d-R%d)%d := by
  have hm : L+R ≡ 0 [MOD d] := by
    show (L+R)%d = 0%d
    rw [Nat.mod_eq_zero_of_dvd h,Nat.zero_mod]
  have hr : R ≡ R%d [MOD d] := by
    show R%d = R%d%d
    rw [Nat.mod_mod]
  have hn : R%d + (d-R%d) ≡ 0 [MOD d] := by
    rw [Nat.add_sub_of_le (Nat.mod_lt _ hd).le]
    show d%d = 0%d
    simp
  rw [add_comm] at hm
  exact Nat.ModEq.add_left_cancel hr (hm.trans hn.symm)

lemma split_word (x c : ℕ) (P : Finset ℕ) :
    let L := P.filter (fun j => j < c)
    let R := P.filter (fun j => ¬ j < c)
    (∀ i ∈ L, (P.filter (fun j => j < i)).card = (L.filter (fun j => j < i)).card) ∧
    (∀ i ∈ R, (P.filter (fun j => j < i)).card = L.card+(R.filter (fun j => j < i)).card) ∧
    (∑ i ∈ P, 2^i*x^(P.filter (fun j => i < j)).card) =
      x^R.card*(∑ i ∈ L, 2^i*x^(L.filter (fun j => i < j)).card) +
        ∑ i ∈ R, 2^i*x^(R.filter (fun j => i < j)).card := by
  intro L R
  have card (p : ℕ → Prop) [DecidablePred p] :
      (P.filter p).card = (L.filter p).card+(R.filter p).card := by
    have cc := card_filter_add_card_filter_not (s := P.filter p) (fun j => j < c)
    unfold L R
    simp only [filter_filter] at cc ⊢
    simpa only [and_comm] using cc.symm
  refine ⟨?_,?_,?_⟩
  · intro i hi
    have h := (mem_filter.mp hi).2
    have he : R.filter (fun j => j < i) = ∅ := by
      ext j
      simp [R]
      omega
    rw [card,he,card_empty,add_zero]
  · intro i hi
    have h := (mem_filter.mp hi).2
    have he : L.filter (fun j => j < i) = L :=
      filter_eq_self.mpr (fun j hj => by have := (mem_filter.mp hj).2; omega)
    rw [card,he]
  · rw [← sum_filter_add_sum_filter_not P (fun j => j < c),mul_sum]
    congr 1
    · refine sum_congr rfl ?_
      intro i hi
      have h := (mem_filter.mp hi).2
      have he : R.filter (fun j => i < j) = R :=
        filter_eq_self.mpr (fun j hj => by have := (mem_filter.mp hj).2; omega)
      rw [card,he,pow_add]
      ring
    · refine sum_congr rfl ?_
      intro i hi
      have h := (mem_filter.mp hi).2
      have he : L.filter (fun j => i < j) = ∅ := by
        ext j
        simp [L]
        omega
      rw [card,he,card_empty,zero_add]

lemma two_obstruction (h : H1) (x m : ℕ) (hx : Odd x) (h3 : 3 ≤ x) (hm : 64 < m)
    (ha : x^2 < 2^m) (hb : 2^m < (x+1)^2)
    (P : Finset ℕ) (hp : P.card = 2) (h0 : 0 ∈ P)
    (pref : ∀ i ∈ P, 2^i ≤ (x+1)^(P.filter (fun j => j < i)).card)
    (hd : (2^m-x^2) ∣ ∑ i ∈ P, 2^i*x^(P.filter (fun j => i < j)).card) : False := by
  obtain ⟨a,ha0,ham,hsum⟩ := two_terms hp h0 x
  have hsub : P.filter (fun j => j < a) ⊆ P.erase a := by
    intro i hi
    obtain ⟨hi,hi'⟩ := mem_filter.mp hi
    exact mem_erase.mpr ⟨hi'.ne,hi⟩
  have hj := card_le_card hsub
  have hc := card_erase_add_one ham
  have hw := (pref a ham).trans (Nat.pow_le_pow_right (by omega : 0 < x+1)
    (show (P.filter (fun j => j < a)).card ≤ 1 by omega))
  rw [pow_one] at hw
  rw [hsum] at hd
  obtain ⟨j,hj1,hj2,hjd⟩ := square_gap x m a hx h3 (by omega) ha0 hw ha hb hd
  exact h x m hx h3 hm ha hb j hj1 hj2 hjd

lemma many_obstruction (h : H2) (x k m : ℕ) (hx : Odd x) (h3 : 3 ≤ x)
    (h5 : x ≠ 5) (h181 : x ≠ 181) (hm : 64 < m) (hk : 3 ≤ k) (hkm : k < m)
    (ha : x^k < 2^m) (hb : 2^m < (x+1)^k)
    (h306 : x = 3 → 306 ≤ k)
    (hc : let w : ℕ := if x = 3 then 196609 else 1
          (2^m)^(2*x)*w ≤ (x^k)^(2*x)*(w+4*x*k))
    (P : Finset ℕ) (hp : P.card = k) (h0 : 0 ∈ P) (high : ∀ i ∈ P, i < m)
    (pref : ∀ i ∈ P, 2^i ≤ (x+1)^(P.filter (fun j => j < i)).card)
    (tail : ∀ i ∈ P, 2^i*x^(k-(P.filter (fun j => j < i)).card) < 2^m)
    (hd : (2^m-x^k) ∣ ∑ i ∈ P, 2^i*x^(P.filter (fun j => i < j)).card) : False := by
  let L := P.filter (fun j => j < m/2)
  let R := P.filter (fun j => ¬ j < m/2)
  have hsize : L.card+R.card = k :=
    (card_filter_add_card_filter_not (fun j => j < m/2)).trans hp
  have dis := h x k m hx h3 h5 h181 hm hk hkm ha hb h306 hc L.card R.card hsize
  obtain ⟨hl,hr,hsum⟩ := split_word x (m/2) P
  rw [hsum] at hd
  have he := fold_mod _ _ _ (Nat.sub_pos_of_lt ha) hd
  refine Set.disjoint_left.mp dis ⟨L,rfl,mem_filter.mpr ⟨h0,by omega⟩,?_,rfl⟩
    ⟨R,rfl,?_,he⟩
  · intro i hi
    have hu := mem_filter.mp hi
    refine ⟨hu.2,?_⟩
    rw [← hl i hi]
    exact ⟨pref i hu.1,tail i hu.1⟩
  · intro i hi
    have hu := mem_filter.mp hi
    refine ⟨le_of_not_gt hu.2,high i hu.1,?_⟩
    rw [← hr i hi]
    exact ⟨pref i hu.1,tail i hu.1⟩

theorem main : H1 → H2 → OMA.R_mo_456471_R1.H2 := by
  intro h1 h2 x hx h5 h181 hc
  obtain ⟨s,k,m,h3,hs,hs',hk,hkm,ha,hb,hd,hw,he,hl,card,low⟩ := necessary x hx hc
  let z : ℕ := if x=3 then 196609 else 1
  have zle : z ≤ 2*x*(s-1)+1 := by
    unfold z
    split
    · rename_i ex
      subst x
      have := descent_three s (k+m) (by omega) hs' he hl low
      omega
    · omega
  have gap := reduce_weight _ _ _ _ z hw zle (by omega)
  have h306 : x=3 → 306 ≤ k := by
    intro ex
    subst x
    apply long_three k m hk ha
    simpa only [z,if_true,show 2*3=6 by decide,show 4*3=12 by decide] using gap
  have hm : 64 < m := by
    by_cases h : x=3
    · have := h306 h
      omega
    exact short x s k m hx h5 h181 (by omega) hs' hk hkm ha hb hd hw he hl
  obtain ⟨P,b,len,sz,first,last,pref,tail,_,eq⟩ :=
    encode x s hx hs hs' (k+m) (distinct_prefix _ _ _ he hl) low
  have hp := sz.trans card
  have hbm : b = m := by omega
  have h0 := first (by omega)
  rw [he,hbm] at last
  rw [he,hbm,hp] at eq tail
  have hdiv : (2^m-x^k) ∣ ∑ i ∈ P, 2^i*x^(P.filter (fun j => i < j)).card := by
    refine ⟨s,?_⟩
    rw [Nat.sub_mul]
    omega
  by_cases hpair : k=2
  · rw [hpair] at ha hb hp hdiv
    exact two_obstruction h1 x m hx h3 hm ha hb P hp h0 pref hdiv
  exact many_obstruction h2 x k m hx h3 h5 h181 hm (by omega) hkm ha hb h306 gap
    P hp h0 (fun i hi => (last i hi).2 hs') pref
    (fun i hi => Nat.lt_of_mul_lt_mul_right (tail i hi)) hdiv

end OMA.R_mo_456471_R1_H2_R1
