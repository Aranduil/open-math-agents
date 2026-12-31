import OMAReductions.R_arxiv_2402_15886_R1_H2_R1_H2_R1
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Credit: @iKzN, with OpenAI Codex.
-- Source: Berkovich and Dhar, arXiv:2402.15886, Conjecture 2.1.
-- The two q-Pascal recurrences are from @MattGaiser, #401344.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1df6c2910e30fc7fc86d9e1db84eeb51b8c94ad0/reductions/arxiv-2402.15886.R1.H2.R1.H2.R1.lean

/-!
Peel off the highest-degree copy of the shorter sum. The two
endpoints N+i=K and M=i both become a single shifted Gaussian
comparison with one extra monomial to pay for. H1 handles that
strict improvement. H2 concerns the other three branches
of two consecutive Pascal expansions in the interior.
-/

namespace OMA.R_arxiv_2402_15886_R1_H2_R1_H2_R1_H2_R1

open OMA.S_arxiv_2402_15886 Polynomial

def H1 : Prop :=
  ∀ L m r e z : ℕ, m+r < L → 0 < e → r+e < m → 0 < z → m+z < L → 2 < e+z →
    ∀ d : ℕ, 0 ≤ (gaussianAt L m - X^e * gaussianAt L r - X^z).coeff d

def H2 : Prop :=
  ∀ K i N M a b u v : ℕ, 4 ≤ K → 0 < i → i < K → K < N + i → i < M →
    M + 2 ≤ N + i → 2 * (N + i) ≤ K + 2 * M →
    u * K = a * i → v * K = b * i → K ≤ a + b →
    (K = 4 → i = 2 → K < a + b) →
    0 < a → a < K → 0 < b → b < K →
    let L := M+N
    let B : ℤ := N + (M:ℤ) + 1
    let T := fun r : ℤ => gaussianAt (L-1) r +
      X ^ ((L:ℤ)-r).toNat * gaussianAt (L-2) (r-2)
    ∀ d : ℕ, 0 ≤ (∑ j ∈ Finset.Icc (-B) B,
      let r : ℤ := M - (K:ℤ)*j
      X ^ (j*(((a:ℤ)+b)*j+b-((u:ℤ)+v))).toNat * T r -
      X ^ (((a:ℤ)+b)*j^2+((b:ℤ)+(u+ (v:ℤ)))*j+v).toNat * T (r-i)).coeff d

-- Begin adapted Pascal lemmas from #401344, credited above.
lemma vanish : ∀ L r : ℕ, L < r → gaussian L r = 0
  | 0, _+1, _ => rfl
  | L+1, r+1, h => by
    rw [gaussian, vanish L (r+1) (by omega), vanish L r (by omega), mul_zero, add_zero]

lemma outside {L : ℕ} {r : ℤ} (h : r < 0 ∨ L < r) : gaussianAt L r = 0 := by
  unfold gaussianAt
  split
  · rfl
  · exact vanish _ _ (by omega)

lemma pas (L : ℕ) (r : ℤ) :
    gaussianAt (L+1) r = gaussianAt L r +
      X ^ ((L:ℤ)+1-r).toNat * gaussianAt L (r-1) := by
  by_cases h : r ≤ 0
  · rw [outside (r := r-1) (Or.inl (by omega)), mul_zero, add_zero]
    rcases h.eq_or_lt with rfl|h
    · cases L <;> rfl
    · rw [outside (Or.inl h), outside (Or.inl h)]
  obtain ⟨s, hs⟩ : ∃ s : ℕ, r = s + (1:ℤ) := ⟨(r-1).toNat, by omega⟩
  subst r
  unfold gaussianAt
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
    show ((s:ℤ)+1).toNat = s+1 by omega, show ((s:ℤ)+1-1).toNat = s by omega,
    show ((L:ℤ)+1-((s:ℤ)+1)).toNat = L-s by omega]
  rfl

-- Establish reverse Pascal on the whole integer row by commuting the two steps.
lemma backwards (L : ℕ) (r : ℤ) :
    gaussianAt (L+1) r = gaussianAt L (r-1) + X ^ r.toNat * gaussianAt L r := by
  induction L generalizing r with
  | zero =>
    by_cases h : r = 0 ∨ r = 1
    · rcases h with rfl|rfl <;> norm_num [gaussianAt, gaussian]
    · rw [outside (L:=1) (r:=r) (by omega), outside (L:=0) (r:=r-1) (by omega),
          outside (L:=0) (r:=r) (by omega), mul_zero, add_zero]
  | succ L ih =>
    have hx : X ^ ((L:ℤ)+2-r).toNat * X ^ (r-1).toNat * gaussianAt L (r-1) =
        X ^ r.toNat * X ^ ((L:ℤ)+1-r).toNat * gaussianAt L (r-1) := by
      by_cases h : r-1 < 0 ∨ L < r-1
      · simp [outside h]
      rw [← pow_add, ← pow_add, show ((L:ℤ)+2-r).toNat + (r-1).toNat =
        r.toNat + ((L:ℤ)+1-r).toNat by omega]
    rw [pas (L+1), Nat.cast_add, Nat.cast_one, show (L:ℤ)+1+1 = L+2 by ring]
    have h := pas L (r-1)
    rw [show (L:ℤ)+1-(r-1) = L+2-r by ring] at h
    linear_combination ih r + X ^ ((L:ℤ)+2-r).toNat * ih (r-1) - h -
      X ^ r.toNat * pas L r + hx

-- End adapted Pascal lemmas.

lemma mirror (L : ℕ) (r : ℤ) : gaussianAt L r = gaussianAt L ((L:ℤ)-r) := by
  induction L generalizing r with
  | zero =>
    by_cases hr : r = 0
    · simp [hr]
    rw [outside (L:=0) (r:=r) (by omega), outside (L:=0) (r:=((0:ℕ):ℤ)-r) (by omega)]
  | succ L ih =>
    rw [pas, backwards, ih r, ih (r-1)]
    push_cast
    ring_nf

lemma peel (L : ℕ) (r : ℤ) (hl : 2 ≤ L) :
    gaussianAt L r = (gaussianAt (L-1) r +
      X ^ ((L:ℤ)-r).toNat * gaussianAt (L-2) (r-2)) +
      X ^ (L-1) * gaussianAt (L-2) (r-1) := by
  obtain ⟨l,rfl⟩ : ∃ t, L = t+2 := ⟨L-2, by omega⟩
  have hp := pas (l+1) r
  rw [backwards l (r-1),show r-1-1 = r-2 by ring] at hp
  have eq : X ^ (((l+1:ℕ):ℤ)+1-r).toNat * X ^ (r-1).toNat * gaussianAt l (r-1) =
      X ^ (l+1) * gaussianAt l (r-1) := by
    by_cases h : r-1 < 0 ∨ (l:ℤ) < r-1
    · simp [outside h]
    rw [← pow_add,show (((l+1:ℕ):ℤ)+1-r).toNat + (r-1).toNat = l+1 by omega]
  rw [hp, mul_add, ← mul_assoc, eq, ← add_assoc]
  rw [show (((l+1:ℕ):ℤ)+1-r) = ((l+2:ℕ):ℤ)-r by omega,
    show l+2-1 = l+1 by omega, show l+2-2 = l by omega]

lemma three (K i N M a b u v : ℕ) (hi : i < K) (hn : N < K) (hm : M < K) :
    borweinSum K i N M a b u v = gaussianAt (M+N) M -
      X^v * gaussianAt (M+N) ((M:ℤ)-i) -
      X^(a-u) * gaussianAt (M+N) ((M:ℤ)+K-i) := by
  unfold borweinSum
  dsimp only
  have sub : ({0,-1} : Finset ℤ) ⊆
      Finset.Icc (-((N:ℤ)+M+1)) ((N:ℤ)+M+1) := by
    intro j h
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc] at *
    omega
  rw [← Finset.sum_subset sub]
  · rw [Finset.sum_pair (by decide : (0:ℤ) ≠ -1)]
    simp only [mul_zero,zero_mul,zero_pow (by decide : 2 ≠ 0),zero_add,sub_zero,
      Int.toNat_zero,pow_zero,one_mul,Int.toNat_natCast,mul_neg_one,sub_neg_eq_add]
    rw [outside (L := M+N) (r := (M:ℤ)+K) (by omega),mul_zero,zero_sub,
      show ((a:ℤ)+b)*(-1)^2 + -((b:ℤ)+(u+(v:ℤ))) + v = a-(u:ℤ) by ring,
      show ((a:ℤ)-u).toNat = a-u by omega]
    ring
  · intro j _ hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    have h : (M:ℤ)-K*j < 0 ∨ ((M+N:ℕ):ℤ) < (M:ℤ)-K*j-i := by
      push_cast
      by_cases pos : 0 < j
      · left; nlinarith [show 1 ≤ j by omega]
      · right; nlinarith [show j ≤ -2 by omega]
    rw [outside (L:=M+N) (r:=(M:ℤ)-K*j) (by omega),
        outside (L:=M+N) (r:=(M:ℤ)-K*j-i) (by omega),mul_zero,mul_zero,sub_zero]

lemma shift_sizes (K i a b u v : ℕ) (hi : 0 < i) (hik : i < K)
    (hu : u*K = a*i) (hv : v*K = b*i)
    (hs : K ≤ a+b) (hex : K = 4 → i = 2 → K < a+b)
    (ha : 0 < a) (ha' : a < K) (hb : 0 < b) (hb' : b < K) :
    0 < v ∧ v < i ∧ 0 < a-u ∧ a-u < K-i ∧ 2 < v+(a-u) := by
  have q : u < a := by nlinarith
  have r : 0 < v := by
    by_contra! h
    rw [show v = 0 by omega, zero_mul] at hv
    exact (Nat.mul_pos hb hi).ne hv
  have s : v < i := by nlinarith
  have e : (a-u)*K = a*(K-i) := by
    rw [Nat.sub_mul, Nat.mul_sub, hu]
  have lt : a-u < K-i := by
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le K)
    rw [e,mul_comm (K-i)]
    exact Nat.mul_lt_mul_of_pos_right ha' (by omega)
  refine ⟨r,s,by omega,lt,?_⟩
  by_contra! h
  rw [show v=1 by omega,one_mul] at hv
  rw [show a-u=1 by omega,one_mul] at e
  have aa : 2*a ≤ K := by nlinarith [show 2 ≤ K-i by omega]
  have bb : 2*b ≤ K := by nlinarith [show 2 ≤ i by omega]
  have eq : i = 2 := by nlinarith [show 2*b=K by omega]
  have eq' : K-i = 2 := by nlinarith [show 2*a=K by omega]
  have := hex (by omega) eq
  omega

lemma bottom (edge : H1) (K i N M a b u v : ℕ) (hi : 0 < i) (hik : i < K)
    (hn : K ≤ N+i) (hm : i ≤ M) (g : M+2 ≤ N+i) (g' : 2*(N+i) ≤ K+2*M)
    (hu : u*K = a*i) (hv : v*K = b*i) (hs : K ≤ a+b)
    (hex : K=4 → i=2 → K < a+b)
    (ha : 0 < a) (ha' : a < K) (hb : 0 < b) (hb' : b < K)
    (stop : N+i=K ∨ M=i) (d : ℕ) : 0 ≤ (borweinSum K i N M a b u v).coeff d := by
  obtain ⟨vp,vl,ep,el,cost⟩ := shift_sizes K i a b u v hi hik hu hv hs hex ha ha' hb hb'
  have one : gaussianAt (M+N) 0 = 1 := by cases M+N <;> rfl
  rw [three K i N M a b u v hik (by omega) (by omega)]
  rcases stop with wall | wall
  · rw [mirror (M+N) ((M:ℤ)+K-i),
        show ((M+N:ℕ):ℤ)-((M:ℤ)+K-i) = 0 by omega,one,mul_one,
        show (M:ℤ)-i = ((M-i:ℕ):ℤ) by omega]
    exact edge (M+N) M (M-i) v (a-u) (by omega) vp (by omega) ep (by omega) cost d
  · rw [show (M:ℤ)-i=0 by omega,one,mul_one,sub_right_comm,
        mirror (M+N) M,mirror (M+N) ((M:ℤ)+K-i),
        show ((M+N:ℕ):ℤ)-M=N by omega,
        show ((M+N:ℕ):ℤ)-((M:ℤ)+K-i)=((N+i-K:ℕ):ℤ) by omega]
    exact edge (M+N) N (N+i-K) (a-u) v (by omega) ep (by omega) vp (by omega) (by omega) d

lemma peel_sum (K i N M a b u v : ℕ) (hi : i < K) (hn : 0 < N) (hm : 0 < M) :
    let L := M+N
    let B : ℤ := N + (M:ℤ) + 1
    let T := fun r : ℤ => gaussianAt (L-1) r +
      X ^ ((L:ℤ)-r).toNat * gaussianAt (L-2) (r-2)
    borweinSum K i N M a b u v =
      (∑ j ∈ Finset.Icc (-B) B,
        let r : ℤ := M - (K:ℤ)*j
        X ^ (j*(((a:ℤ)+b)*j+b-((u:ℤ)+v))).toNat * T r -
        X ^ (((a:ℤ)+b)*j^2+((b:ℤ)+(u+ (v:ℤ)))*j+v).toNat * T (r-i)) +
      X^(L-1)*borweinSum K i (N-1) (M-1) a b u v := by
  intro L B T
  have hl : 2 ≤ L := by unfold L; omega
  let C := ((N-1:ℕ):ℤ)+((M-1:ℕ):ℤ)+1
  let U : ℤ → Polynomial ℤ := fun j : ℤ => X ^ (j*(((a:ℤ)+b)*j+b-((u:ℤ)+v))).toNat
  let V : ℤ → Polynomial ℤ := fun j : ℤ => X ^ (((a:ℤ)+b)*j^2+((b:ℤ)+(u+(v:ℤ)))*j+v).toNat
  let r := fun j : ℤ => (M:ℤ) - K*j
  let f := fun j => U j * gaussianAt (L-2) (r j-1) -
      V j * gaussianAt (L-2) (r j-i-1)
  have short : borweinSum K i (N-1) (M-1) a b u v = ∑ j ∈ Finset.Icc (-B) B, f j := by
    have cut : Finset.Icc (-C) C ⊆ Finset.Icc (-B) B := by
      intro j hj
      simp only [Finset.mem_Icc, B, C] at *
      omega
    rw [← Finset.sum_subset cut]
    · unfold borweinSum
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [f,U,V,r]
      rw [show M-1+(N-1)=L-2 by unfold L; omega,
          show ((M-1:ℕ):ℤ)-(K:ℤ)*j = (M:ℤ)-K*j-1 by omega,
          show (M:ℤ)-K*j-1-i = (M:ℤ)-K*j-i-1 by ring]
    · intro j _ hj
      simp only [Finset.mem_Icc,C] at hj
      have far : r j-1 < 0 ∨ ((L-2:ℕ):ℤ) < r j-i-1 := by
        unfold r L
        rcases lt_or_ge j 0 with neg | pos
        · have step : (K:ℤ)*(j+1) ≤ j+1 := by nlinarith
          rw [mul_add,mul_one] at step
          right; omega
        · have step : j ≤ (K:ℤ)*j := by nlinarith
          left; omega
      unfold f
      rw [outside (L:=L-2) (r:=r j-1) (by omega), outside (L:=L-2) (r:=r j-i-1)
        (by omega),mul_zero,mul_zero,sub_zero]
  rw [short, Finset.mul_sum, ← Finset.sum_add_distrib]
  unfold borweinSum
  refine Finset.sum_congr rfl fun j _ => ?_
  change U j * gaussianAt L (r j) - V j * gaussianAt L (r j-i) =
    U j*T (r j) - V j*T (r j-i) + X^(L-1)*f j
  rw [peel L (r j) hl, peel L (r j-i) hl]
  unfold f T
  ring

theorem main : H1 → H2 → OMA.R_arxiv_2402_15886_R1_H2_R1_H2_R1.H2 := by
  intro edge interior K i N M a b u v hk hi hik hn hm g g' hu hv hs hex ha ha' hb hb' d
  induction M generalizing N d with
  | zero => omega
  | succ m ih =>
    by_cases wall : N+i=K ∨ m+1=i
    · exact bottom edge K i N (m+1) a b u v hi hik hn hm g g' hu hv hs hex ha ha' hb hb' wall d
    have hn' : K < N+i := by omega
    have hm' : i < m+1 := by omega
    have good := interior K i N (m+1) a b u v hk hi hik hn' hm' g g' hu hv hs hex ha ha' hb hb' d
    rw [peel_sum K i N (m+1) a b u v hik (by omega) (by omega), coeff_add, coeff_X_pow_mul']
    refine add_nonneg good ?_
    split
    · apply ih <;> omega
    · exact le_rfl

end OMA.R_arxiv_2402_15886_R1_H2_R1_H2_R1_H2_R1
