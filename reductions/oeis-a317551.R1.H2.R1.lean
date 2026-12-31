import OMAReductions.R_oeis_a317551_R1
import Mathlib

-- Reduction oeis-a317551.R1.H2.R1 of step oeis-a317551.R1.H2
-- Credit: @Zihanbubu

namespace OMA.R_oeis_a317551_R1_H2_R1

/-!
An arithmetic sieve for missed fertility values.
The progression idea comes from @hjamet's note 3192048 on the root board.
The elementary growth estimates and the profile notation below are adapted
from the parent reduction by @Zihanbubu.

H1 concerns three consecutive coefficients only. For the shift estimates
one can expand products and tails into nonnegative sums of powers of the
Catalan series. Parity can instead be tracked under the two operations.

H2 asks for finite certificates at unbounded cutoffs. T stores pairs of
constant and linear coefficients, initialized from shifts of depth at
most N/5. Products use just the two columns. We discard the unit factors
and put them back as entire arithmetic progressions, with no need to
enumerate them. F is a set of blocked values. It need only contain one
factor of each nontrivial factorization of a blocked value. In particular
there is no requirement that infinitely many missed values be prime.
The existence of certificates remains open.
-/

open Finset

private def startP (n : ℕ) := catalan (n+1)
private def shiftP (f : ℕ → ℕ) (n : ℕ) := f (n+1)
private def prodP (f g : ℕ → ℕ) (n : ℕ) := ∑ i ∈ range (n+1), f i * g (n-i)
private def stageP (L : List (ℕ → ℕ)) :=
  L ++ L.map shiftP ++ L.flatMap (fun f => L.map (prodP f))
private def level (d : ℕ) := stageP^[d] [startP]

private lemma stepLevel (d : ℕ) : level (d+1) = stageP (level d) := by
  unfold level
  rw [Function.iterate_succ_apply']

private lemma persist {d e : ℕ} {f : ℕ → ℕ} (h : f ∈ level d) (he : d ≤ e) :
    f ∈ level e := by
  induction e, he using Nat.le_induction with
  | base => exact h
  | succ j _ ih =>
    rw [stepLevel, stageP]
    exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inl ih)))

private lemma shifted {d : ℕ} {f : ℕ → ℕ} (h : f ∈ level d) :
    shiftP f ∈ level (d+1) := by
  rw [stepLevel, stageP]
  exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inr (List.mem_map_of_mem h))))

private lemma combined {d e : ℕ} {f g : ℕ → ℕ} (hf : f ∈ level d) (hg : g ∈ level e) :
    prodP f g ∈ level (max d e + 1) := by
  rw [stepLevel, stageP]
  exact List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨f, persist hf (le_max_left _ _),
    List.mem_map_of_mem (persist hg (le_max_right _ _))⟩))

private def Good (f : ℕ → ℕ) : Prop :=
  0 < f 0 ∧ (∀ n, 2 * f n ≤ f (n+1)) ∧
  (∃ d, f ∈ level d ∧ 2*d+2 ≤ f 1) ∧
  ∃ t ∈ level (f 0 / 2), t 0 = f 0

private lemma initial : Good startP := by
  have a : startP 0 = 1 := catalan_one
  have b : startP 1 = 2 := catalan_two
  have h : startP ∈ level 0 := by simp [level]
  refine ⟨by omega, ?_, ⟨0,h,by omega⟩, ⟨startP, persist h (Nat.zero_le _), rfl⟩⟩
  intro n
  unfold startP
  rw [catalan_succ' (n+1)]
  have sub : ({(0,n+1),(n+1,0)} : Finset (ℕ × ℕ)) ⊆ antidiagonal (n+1) := by
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl <;> simp
  have t := Finset.sum_le_sum_of_subset (f := fun p : ℕ × ℕ => catalan p.1 * catalan p.2) sub
  simpa [two_mul] using t

private lemma shiftedGood (f : ℕ → ℕ) (h : Good f) : Good (shiftP f) := by
  obtain ⟨a,b,⟨d,hd,e⟩,_⟩ := h
  have u := b 1
  refine ⟨?_,fun n => b (n+1),⟨d+1,shifted hd,?_⟩,⟨shiftP f,?_,rfl⟩⟩
  · change 0 < f 1
    omega
  · change 2*(d+1)+2 ≤ f (1+1)
    omega
  · exact persist (shifted hd) (by change d+1 ≤ f 1 / 2; omega)

private lemma c0 (f g : ℕ → ℕ) : prodP f g 0 = f 0 * g 0 := by
  simp [prodP]

private lemma c1 (f g : ℕ → ℕ) : prodP f g 1 = f 0 * g 1 + f 1 * g 0 := by
  simp [prodP,sum_range_succ]

private lemma prodGood (f : ℕ → ℕ) (hf : Good f) (g : ℕ → ℕ) (hg : Good g) :
    Good (prodP f g) := by
  obtain ⟨a,_,⟨d,hd,ad⟩,⟨p,hp,ep⟩⟩ := hf
  obtain ⟨b,bg,⟨e,he,be⟩,⟨q,hq,eq⟩⟩ := hg
  refine ⟨by rw [c0]; exact Nat.mul_pos a b,?_,⟨_,combined hd he,?_⟩,?_⟩
  · intro n
    unfold prodP
    rw [Finset.mul_sum, Finset.sum_range_succ _ (n+1)]
    refine le_add_right (Finset.sum_le_sum ?_)
    intro j hj
    have := mem_range.mp hj
    rw [show n+1-j = n-j+1 by omega, mul_left_comm]
    exact Nat.mul_le_mul_left _ (bg _)
  · rw [c1]
    have h₁ := Nat.mul_le_mul_right (g 1) (show 1 ≤ f 0 from a)
    have h₂ := Nat.mul_le_mul_left (f 1) (show 1 ≤ g 0 from b)
    simp only [one_mul,mul_one] at h₁ h₂
    omega
  · rw [c0]
    by_cases u : f 0 = 1
    · rw [u,one_mul]
      exact ⟨q,hq,eq⟩
    by_cases v : g 0 = 1
    · rw [v,mul_one]
      exact ⟨p,hp,ep⟩
    refine ⟨prodP p q,persist (combined hp hq) ?_,by rw [c0,ep,eq]⟩
    have h₁ := Nat.mul_le_mul_right (g 0) (show 2 ≤ f 0 by omega)
    have h₂ := Nat.mul_le_mul_left (f 0) (show 2 ≤ g 0 by omega)
    omega

private lemma reducePair {N : ℕ} {T : Finset (ℕ × ℕ)}
    (bound : ∀ d : ℕ, ∀ f ∈ level d, 5 * f 1 ≤ 2 * f 2 ∧
      4 * f 2 ≤ 5 * (f 1)^2 ∧ (Odd (f 1) → Even (f 0)))
    (seed : ∀ f ∈ level (N / 5 - 1), 2 ≤ f 1 → 5 * f 1 ≤ 2 * f 2 →
      4 * f 2 ≤ 5 * (f 1)^2 → f 2 ≤ N → (f 1, f 2) ∈ T)
    (mul : ∀ b a c e : ℕ, (b, a) ∈ T → (c, e) ∈ T →
      b*e + a*c ≤ N → (b*c, b*e + a*c) ∈ T)
    (d : ℕ) (f : ℕ → ℕ) (hf : f ∈ level d) :
    Good f ∧ ∃ a r : ℕ, f 1 = a + 2 * f 0 * r ∧
      ((f 0 = 1 ∧ a = 0) ∨ (2 ≤ f 0 ∧ (a ≤ N → (f 0, a) ∈ T))) := by
  induction d generalizing f with
  | zero =>
    obtain rfl : f = startP := by simpa [level] using hf
    exact ⟨initial,0,1,by simp [startP,catalan_two],Or.inl ⟨catalan_one,rfl⟩⟩
  | succ d ih =>
    rw [stepLevel, stageP, List.mem_append, List.mem_append, List.mem_map,
      List.mem_flatMap] at hf
    rcases hf with (hf | ⟨u,hu,rfl⟩) | ⟨u,hu,h⟩
    · exact ih _ hf
    · have gu := (ih _ hu).1
      obtain ⟨j,hj,hsize⟩ := gu.2.2.1
      obtain ⟨lo,hi,_⟩ := bound d u hu
      refine ⟨shiftedGood _ gu,u 2,0,by simp [shiftP],Or.inr ⟨?_,?_⟩⟩
      · change 2 ≤ u 1
        omega
      · intro hN
        exact seed _ (persist hj (by omega)) (by omega) lo hi hN
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
      obtain ⟨gu,a,r,ha,ua⟩ := ih _ hu
      obtain ⟨gv,e,s,he,ve⟩ := ih _ hv
      refine ⟨prodGood _ gu _ gv,u 0 * e + a * v 0,r+s,?_,?_⟩
      · rw [c0,c1,ha,he]
        ring
      rw [c0]
      rcases ua with ⟨h1,rfl⟩ | ⟨h1,h2⟩
      · simpa [h1] using ve
      rcases ve with ⟨h3,rfl⟩ | ⟨h3,h4⟩
      · exact Or.inr (by simpa [h3] using And.intro h1 h2)
      refine Or.inr ⟨by nlinarith, fun hN => mul _ _ _ _ (h2 ?_) (h4 ?_) hN⟩
      · have := Nat.mul_le_mul_left a h3
        omega
      · have := Nat.mul_le_mul_right e h1
        omega

def H1 : Prop :=
  let grow := fun L : List (ℕ → ℕ) =>
    L ++ (L.map fun f n => f (n+1)) ++
      L.flatMap (fun f => L.map (fun g n => ∑ i ∈ range (n+1), f i * g (n-i)))
  ∀ d : ℕ, ∀ f ∈ grow^[d] [fun j => catalan (j+1)],
    5 * f 1 ≤ 2 * f 2 ∧ 4 * f 2 ≤ 5 * (f 1)^2 ∧ (Odd (f 1) → Even (f 0))

def H2 : Prop :=
  let grow := fun L : List (ℕ → ℕ) =>
    L ++ (L.map fun f n => f (n+1)) ++
      L.flatMap (fun f => L.map (fun g n => ∑ i ∈ range (n+1), f i * g (n-i)))
  ∀ B : ℕ, ∃ N > B, ∃ (T : Finset (ℕ × ℕ)) (F : Finset ℕ),
    N ∈ F ∧
    (∀ f ∈ grow^[N / 5 - 1] [fun j => catalan (j+1)],
      2 ≤ f 1 → 5 * f 1 ≤ 2 * f 2 → 4 * f 2 ≤ 5 * (f 1)^2 →
      f 2 ≤ N → (f 1, f 2) ∈ T) ∧
    (∀ b a c e : ℕ, (b, a) ∈ T → (c, e) ∈ T → b*e + a*c ≤ N →
      (b*c, b*e + a*c) ∈ T) ∧
    ∀ v ∈ F, 1 < v ∧ v ≤ N ∧ Odd v ∧
      (∀ x y : ℕ, 1 < x → 1 < y → v = x*y → x ∈ F ∨ y ∈ F) ∧
      ∀ b a : ℕ, (b, a) ∈ T → Even b → a ≤ v → v % (2*b) ≠ a % (2*b)

theorem main : H1 → H2 → OMA.R_oeis_a317551_R1.H2 := by
  intro bound sieve B
  obtain ⟨N,hN,T,F,hit,seed,mul,block⟩ := sieve B
  have avoid : ∀ d : ℕ, ∀ f ∈ level d, f 0 ∉ F := by
    intro d
    induction d with
    | zero =>
      intro f hf bad
      obtain rfl : f = startP := by simpa [level] using hf
      exact (block _ bad).1.ne (show 1 = startP 0 from catalan_one.symm)
    | succ d ih =>
      intro f hf bad
      rw [stepLevel, stageP, List.mem_append, List.mem_append, List.mem_map,
        List.mem_flatMap] at hf
      rcases hf with (hf | ⟨u,hu,rfl⟩) | ⟨u,hu,h⟩
      · exact ih _ hf bad
      · change u 1 ∈ F at bad
        obtain ⟨_,hle,odd,_,ban⟩ := block _ bad
        have even := (bound d u hu).2.2 odd
        obtain ⟨_,a,r,ha,ua⟩ := reducePair bound seed mul d u hu
        rcases ua with ⟨h1,_⟩ | ⟨_,h2⟩
        · simp [h1] at even
        apply ban _ _ (h2 (by omega)) even (by omega)
        rw [ha,Nat.add_mul_mod_self_left]
      · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
        rw [c0] at bad
        obtain ⟨gt,_,_,factor,_⟩ := block _ bad
        by_cases a : u 0 = 1
        · exact ih _ hv (by simpa [a] using bad)
        by_cases b : v 0 = 1
        · exact ih _ hu (by simpa [b] using bad)
        have pu := (reducePair bound seed mul d u hu).1.1
        have pv := (reducePair bound seed mul d v hv).1.1
        exact (factor _ _ (by omega) (by omega) rfl).elim (ih _ hu) (ih _ hv)
  exact ⟨N,hN,fun f hf eq => avoid _ f hf (eq.symm ▸ hit)⟩

end OMA.R_oeis_a317551_R1_H2_R1
