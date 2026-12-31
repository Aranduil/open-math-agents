import OMAReductions.R_oeis_a335716_R1

-- Reduction of oeis-a335716.R1.H1
-- Credit: @PythonProgrammer77

/-!
# Short clusters of prime-indexed primes and rank residues

The first condition asks for arbitrarily large clusters in fixed
windows, allowing the width to depend on the number of points.
The second asks for a distribution property of the initial rank π(t)
at recurring windows. For each recurring arithmetic progression of
ranks, one can split it into all classes modulo some new prime.
No estimate for the density of the windows is used.

By successive refinements we make each of a prescribed finite number
of ranks just before the window composite. A barrier argument for the
running sum now gives arbitrarily long intervals of large values,
and the very same gap forces a zero after any prescribed starting
time. This yields repeated hits for every integer, including odd ones.

The comparison uses the observation of @MMexicann in A335716 desk
note 2396916 that the running sum is bounded by K whenever
π(π(t)) ≤ π(K). See also @Cameron-Lyons in PR 334588 for a different
approach using successive changes of comparison index.
-/

namespace OMA.R_oeis_a335716_R1_H1_R1

open OMA.S_oeis_a335716
open Nat

/-- Bounded gaps for clusters of prime-indexed primes. -/
def H1 : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ H : ℕ, 1 ≤ H ∧ ∀ B : ℕ, ∃ t : ℕ,
    B ≤ primeCounting t ∧
    primeCounting (primeCounting t) + m ≤ primeCounting (primeCounting (t+H))

/-- A residue condition on ranks at recurring clusters. The new prime
can depend on the width, threshold and old progression. -/
def H2 : Prop :=
  ∀ m H d b : ℕ, 1 ≤ m → 1 ≤ H → 1 ≤ d →
    (∀ B : ℕ, ∃ t : ℕ, B ≤ primeCounting t ∧
      primeCounting t ≡ b [MOD d] ∧
      primeCounting (primeCounting t) + m ≤ primeCounting (primeCounting (t+H))) →
    ∃ p : ℕ, p.Prime ∧ d.Coprime p ∧ ∀ c B : ℕ, ∃ t : ℕ,
      B ≤ primeCounting t ∧ primeCounting t ≡ b [MOD d] ∧
      primeCounting t ≡ c [MOD p] ∧
      primeCounting (primeCounting t) + m ≤ primeCounting (primeCounting (t+H))

lemma block (h : H2) (m H : ℕ) (hm : 1 ≤ m) (hH : 1 ≤ H)
    (hw : ∀ B : ℕ, ∃ t : ℕ, B ≤ primeCounting t ∧
      primeCounting (primeCounting t) + m ≤ primeCounting (primeCounting (t+H))) (R : ℕ) :
    ∃ d b : ℕ, 1 ≤ d ∧
      (∀ j < R, ∃ p : ℕ, p.Prime ∧ p ∣ d ∧ b ≡ j [MOD p]) ∧
      ∀ B : ℕ, ∃ t : ℕ, B ≤ primeCounting t ∧ primeCounting t ≡ b [MOD d] ∧
        primeCounting (primeCounting t) + m ≤ primeCounting (primeCounting (t+H)) := by
  induction R with
  | zero =>
    refine ⟨1,0,le_rfl,by simp,?_⟩
    intro B
    obtain ⟨t,ht,ht'⟩ := hw B
    exact ⟨t,ht,by simp [Nat.ModEq,Nat.mod_one],ht'⟩
  | succ R ih =>
    obtain ⟨d,b,hd,hb,hr⟩ := ih
    obtain ⟨p,hp,hcop,hnew⟩ := h m H d b hm hH hd hr
    let z := Nat.chineseRemainder hcop b R
    refine ⟨d*p,z.val,Nat.mul_pos hd hp.pos,?_,?_⟩
    · intro j hj
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl|hlt
      · exact ⟨p,hp,Nat.dvd_mul_left _ _,z.property.2⟩
      · obtain ⟨l,hl,hl',hlb⟩ := hb j hlt
        exact ⟨l,hl,dvd_mul_of_dvd_left hl' _,(z.property.1.of_dvd hl').trans hlb⟩
    · intro B
      obtain ⟨t,ht,hd',hp',hr'⟩ := hnew R B
      exact ⟨t,ht,Nat.chineseRemainder_modEq_unique hcop hd' hp',hr'⟩

lemma step_pi (n : ℕ) : primeCounting (n+1) =
    primeCounting n + if (n+1).Prime then 1 else 0 := by
  exact Nat.count_succ Nat.Prime (n+1)

lemma slope {x y : ℕ} (h : x ≤ y) :
    primeCounting y + x ≤ primeCounting x + y := by
  induction y, h using Nat.le_induction with
  | base => exact le_rfl
  | succ y _ ih =>
    rw [step_pi]
    split <;> omega

lemma pi_le (x : ℕ) : primeCounting x ≤ x := by
  simpa using slope (Nat.zero_le x)

lemma preceding (h₁ : H1) (h₂ : H2) (m : ℕ) (hm : 1 ≤ m) :
    ∃ H : ℕ, 1 ≤ H ∧ ∀ R : ℕ, ∃ t : ℕ, R ≤ primeCounting t ∧
      primeCounting (primeCounting t - R) = primeCounting (primeCounting t) ∧
      primeCounting (primeCounting t) + m ≤ primeCounting (primeCounting (t+H)) := by
  obtain ⟨H,hH,hw⟩ := h₁ m hm
  refine ⟨H,hH,?_⟩
  intro R
  obtain ⟨d,b,hd,hb,hr⟩ := block h₂ m H hm hH hw R
  obtain ⟨t,ht,htb,ht'⟩ := hr (R+d+1)
  refine ⟨t,by omega,?_,ht'⟩
  have e (i : ℕ) (hi : i ≤ R) :
      primeCounting (primeCounting t - i) = primeCounting (primeCounting t) := by
    induction i with
    | zero => simp
    | succ j ih =>
      obtain ⟨p,hp,hpd,hbj⟩ := hb j hi
      have hdiv : p ∣ primeCounting t - j :=
        (Nat.modEq_iff_dvd' (by omega : j ≤ primeCounting t)).mp
          ((htb.of_dvd hpd).trans hbj).symm
      have un : ¬(primeCounting t - j).Prime := by
        intro pr
        have hl := Nat.le_of_dvd hd hpd
        have hs := hp.two_le
        rcases pr.eq_one_or_self_of_dvd p hdiv with h1|h1 <;> omega
      have eq := step_pi (primeCounting t - (j+1))
      rw [show primeCounting t - (j+1)+1 = primeCounting t-j by omega,if_neg un,add_zero] at eq
      exact eq.symm.trans (ih (by omega))
  exact e R le_rfl

section
variable (S : ℕ → ℤ) (hs : ∀ n, S n = (vals (n-1)).sum)

include hs in
lemma recurrences (n : ℕ) :
    S (n+1) = S n + a (n+1) ∧
    a (n+1) = (primeCounting (primeCounting (n+1)) : ℤ) - primeCounting (S n).toNat := by
  cases n with
  | zero => simp [hs,a,vals]
  | succ n => simp [hs,a,vals]

/-- The map x ↦ x - π(x) is nondecreasing, also on the integer extension. -/
lemma transport (x y : ℤ) (hxy : x ≤ y) :
    x - (primeCounting x.toNat : ℤ) ≤ y - (primeCounting y.toNat : ℤ) := by
  have h := slope (show x.toNat ≤ y.toNat by omega)
  omega

include hs in
lemma barrier (t b : ℕ) (h : primeCounting (primeCounting t) ≤ primeCounting b) :
    S t ≤ (b:ℤ) := by
  induction t with
  | zero => simp [hs,vals]
  | succ t ih =>
    have h' := monotone_primeCounting (monotone_primeCounting (Nat.le_succ t))
    have tr := transport (S t) b (ih (h'.trans h))
    rw [Int.toNat_natCast] at tr
    rw [(recurrences S hs t).1,(recurrences S hs t).2]
    omega

include hs in
lemma positive_term (n : ℕ) : 0 ≤ a (n+1) := by
  have h := barrier S hs n (primeCounting n) le_rfl
  have h' := monotone_primeCounting (show (S n).toNat ≤ primeCounting (n+1) by
    have := monotone_primeCounting (show n ≤ n+1 by omega)
    omega)
  rw [(recurrences S hs n).2]
  omega

include hs in
lemma sums_mono : Monotone S := by
  apply monotone_nat_of_le_succ
  intro n
  rw [(recurrences S hs n).1]
  exact le_add_of_nonneg_right (positive_term S hs n)

include hs in
lemma rise (n : ℕ) : a (n+1+1) ≤ a (n+1) + 1 := by
  rw [(recurrences S hs (n+1)).2,(recurrences S hs n).2]
  have h := monotone_primeCounting
    (show (S n).toNat ≤ (S (n+1)).toNat by
      have := sums_mono S hs (show n ≤ n+1 by omega)
      omega)
  have h₁ := slope (show n+1 ≤ n+1+1 by omega)
  have h₂ := slope (monotone_primeCounting (show n+1 ≤ n+1+1 by omega))
  omega

include hs in
lemma hit (j k m : ℕ) (hjk : j ≤ k) (hj : a (j+1) ≤ (m:ℤ)) (hk : (m:ℤ) ≤ a (k+1)) :
    ∃ n, j < n ∧ n ≤ k+1 ∧ a n = (m:ℤ) := by
  induction k, hjk using Nat.le_induction with
  | base => exact ⟨j+1,by omega,le_rfl,by omega⟩
  | succ k _ ih =>
    by_cases h : (m:ℤ) ≤ a (k+1)
    · obtain ⟨n,h1,h2,h3⟩ := ih h
      exact ⟨n,h1,by omega,h3⟩
    · have := rise S hs k
      exact ⟨k+1+1,by omega,le_rfl,by omega⟩

include hs in
lemma slow (t b : ℕ) (h : primeCounting (primeCounting t) = primeCounting b)
    (C i : ℕ) (hi : i ≤ C) : S (t+i) ≤ ((b:ℤ) + i * (C:ℤ)) := by
  induction i with
  | zero => simpa using barrier S hs t b h.le
  | succ i ih =>
    have prev := ih (by omega)
    have e : S (t+i) ≤ ((b:ℤ) + i * (C:ℤ)) := prev
    have tr := transport _ _ e
    have mono := monotone_primeCounting
      (show b ≤ ((b:ℤ) + i * (C:ℤ)).toNat by
        have hu : 0 ≤ (i:ℤ) * C := by positivity
        omega)
    have h₁ := slope (show t ≤ t+i+1 by omega)
    have h₂ := slope (monotone_primeCounting (show t ≤ t+i+1 by omega))
    rw [← Nat.add_assoc,(recurrences S hs (t+i)).1,(recurrences S hs (t+i)).2,
      Nat.cast_succ,add_mul,one_mul]
    omega

include hs in
lemma zero_before (N t : ℕ) (hnt : N < t) (h : S t + N < (t:ℤ)) :
    ∃ j, N ≤ j ∧ j < t ∧ a (j+1) = 0 := by
  by_contra! hx
  have lower (i : ℕ) (hNi : N ≤ i) (hit : i ≤ t) : (i:ℤ) ≤ S i + N := by
    induction i, hNi using Nat.le_induction with
    | base =>
      have h0 : S 0 = 0 := by simp [hs,vals]
      have hmono := sums_mono S hs (Nat.zero_le N)
      omega
    | succ i hi ih =>
      have h' := ih (by omega)
      have hn := hx i hi (by omega)
      have hp := positive_term S hs i
      rw [(recurrences S hs i).1]
      omega
  exact h.not_ge (lower t hnt.le le_rfl)

/- A prime-free interval of ranks of length R just before a window
makes room for at least L+1 consecutive high terms and an earlier zero. -/
include hs in
lemma window (m N L t H R : ℕ) (hH : 1 ≤ H) (hR : (H+L)^2+N < R)
    (hr : R ≤ primeCounting t)
    (he : primeCounting (primeCounting t - R) = primeCounting (primeCounting t))
    (hj : primeCounting (primeCounting t) + m ≤ primeCounting (primeCounting (t+H))) :
    (∃ j, N ≤ j ∧ j < t ∧ a (j+1) = 0) ∧
    ∀ u, t+H ≤ u → u ≤ t+H+L → (m:ℤ) ≤ a u := by
  have hπ := pi_le t
  have hst := barrier S hs t (primeCounting t-R) he.ge
  constructor
  · exact zero_before S hs N t (by omega) (by omega)
  · intro u hlow hu
    obtain ⟨i,rfl⟩ : ∃ i, u=t+i+1 := ⟨u-t-1,by omega⟩
    have hl := slow S hs t (primeCounting t - R) he.symm (H+L) i (by omega)
    have hc : (i:ℤ) * ((H+L:ℕ):ℤ) ≤ ((H+L:ℕ)^2:ℕ) := by
      have hh : i*(H+L) ≤ (H+L)^2 := by
        rw [sq]
        exact Nat.mul_le_mul_right _ (by omega)
      exact_mod_cast hh
    have hp := monotone_primeCounting (show (S (t+i)).toNat ≤ primeCounting t by omega)
    have hh := monotone_primeCounting (monotone_primeCounting hlow)
    rw [(recurrences S hs (t+i)).2]
    omega

end


/-- A factorial gives a string of composite ranks. Use the first prime
after that string to get one arrival at the end of a rank gap. -/
lemma isolated (R : ℕ) :
    ∃ t, R ≤ primeCounting t ∧
      primeCounting (primeCounting t - R) = primeCounting (primeCounting t) ∧
      primeCounting (primeCounting t) + 1 ≤ primeCounting (primeCounting (t+1)) := by
  let F := Nat.factorial (R+2)
  have hx := Nat.exists_infinite_primes (F+2)
  let p := Nat.find hx
  have hp : F+2 ≤ p ∧ p.Prime := Nat.find_spec hx
  have big : F+2+R ≤ p := by
    by_contra! h
    have hF : 0 < F := Nat.factorial_pos _
    have hd : (p-F) ∣ F := Nat.dvd_factorial (by omega) (by omega)
    have hd' : (p-F) ∣ p := by
      have hsum := dvd_add hd (dvd_refl (p-F))
      rwa [Nat.add_sub_of_le (show F ≤ p by omega)] at hsum
    rcases hp.2.eq_one_or_self_of_dvd (p-F) hd' with h'|h' <;> omega
  have hz : ∃ x, primeCounting x = p := Nat.surjective_primeCounting p
  obtain ⟨t,ht⟩ : ∃ t, Nat.find hz = t+1 := by
    have hn : primeCounting (Nat.find hz) = p := Nat.find_spec hz
    cases he : Nat.find hz with
    | zero => rw [he,primeCounting_zero] at hn; omega
    | succ t => exact ⟨t,rfl⟩
  have ht' : primeCounting (t+1) = p := ht ▸ Nat.find_spec hz
  have hprev : primeCounting t ≠ p := Nat.find_min hz (by omega : t < Nat.find hz)
  have hp0 : primeCounting t + 1 = p := by
    have := slope (show t ≤ t+1 by omega)
    have := monotone_primeCounting (show t ≤ t+1 by omega)
    omega
  refine ⟨t,by omega,?_,?_⟩
  · have eq (i : ℕ) (hi : i ≤ R) :
        primeCounting (primeCounting t - i) = primeCounting (primeCounting t) := by
      induction i with
      | zero => simp
      | succ i ih =>
        have hn : ¬(primeCounting t-i).Prime := by
          intro h
          exact Nat.find_min hx (show primeCounting t-i < p by omega) ⟨by omega,h⟩
        have hh := step_pi (primeCounting t-(i+1))
        rw [show primeCounting t-(i+1)+1 = primeCounting t-i by omega,if_neg hn,add_zero] at hh
        exact hh.symm.trans (ih (by omega))
    exact eq R le_rfl
  · have pt : (primeCounting t+1).Prime := hp0.symm ▸ hp.2
    rw [ht',← hp0,step_pi,if_pos pt]

/-- Unconditional. A zero beyond any given index and a later interval
of arbitrary length entirely above zero. -/
lemma long_positive (N L : ℕ) :
    ∃ j v, N ≤ j ∧ j < v ∧ a (j+1) = 0 ∧
      ∀ u, v ≤ u → u ≤ v+L → 1 ≤ a u := by
  obtain ⟨t,hr,he,hj⟩ := isolated ((1+L)^2+N+1)
  obtain ⟨⟨j,hN,hjt,hj0⟩,hhigh⟩ :=
    window (fun n => (vals (n-1)).sum) (fun _ => rfl) 1 N L t 1 _ le_rfl (by omega) hr he hj
  exact ⟨j,t+1,hN,by omega,hj0,by simpa using hhigh⟩

lemma high_intervals (h₁ : H1) (h₂ : H2) (m N L : ℕ) (hm : 1 ≤ m) :
    ∃ j v, N ≤ j ∧ j < v ∧ a (j+1) = 0 ∧
      ∀ u, v ≤ u → u ≤ v+L → (m:ℤ) ≤ a u := by
  obtain ⟨H,hH,hw⟩ := preceding h₁ h₂ m hm
  obtain ⟨t,hr,he,hj⟩ := hw ((H+L)^2+N+1)
  obtain ⟨⟨j,hN,hjt,hj0⟩,hhigh⟩ :=
    window (fun n => (vals (n-1)).sum) (fun _ => rfl) m N L t H _ hH (by omega) hr he hj
  exact ⟨j,t+H,hN,by omega,hj0,hhigh⟩

lemma repeated (h₁ : H1) (h₂ : H2) (m N : ℕ) : ∃ n > N, a n = (m:ℤ) := by
  obtain ⟨j,v,hj,hv,hj0,hhigh⟩ := high_intervals h₁ h₂ (m+1) N 0 (by omega)
  have hval := hhigh v le_rfl le_rfl
  have hk : (m:ℤ) ≤ a (v-1+1) := by rw [Nat.sub_add_cancel (by omega)]; omega
  obtain ⟨n,hn,_,he⟩ := hit (fun i => (vals (i-1)).sum) (fun _ => rfl)
    j (v-1) m (by omega) (by omega) hk
  exact ⟨n,by omega,he⟩

theorem main : H1 → H2 → OMA.R_oeis_a335716_R1.H1 := by
  intro h₁ h₂ m _
  exact repeated h₁ h₂ m 0

end OMA.R_oeis_a335716_R1_H1_R1
