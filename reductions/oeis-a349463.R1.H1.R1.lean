import OMAReductions.R_oeis_a349463_R1
import Mathlib

-- Reduction oeis-a349463.R1.H1.R1 of step oeis-a349463.R1.H1
-- Credit: @Zihanbubu

namespace OMA.R_oeis_a349463_R1_H1_R1

/-!
# One specialization for the coverage part of Ulam rigidity

For H1 of #413499. Compare Sheydvasser, The Ulam Sequence of the
Integer Polynomial Ring (arXiv:1910.00109), and OEIS A349463.
No rigidity result is assumed.

H1 lives entirely in the ordered group. H2 is a test only at X = 4,
only on endpoints. For the same block the sum of two distinct integers
misses both extreme sums. We keep this margin under specialization.
Nontrivial blocks need not retain positive length: for example the
symbolic interval [40X+8,41X+4] collapses at 4.

Affine interpolation and an explicit choice of the smaller summand
recover coverage at every point, with no upper restriction on X.
Uniqueness and exclusion in gaps are separate steps of the parent.
-/

open OMA.S_oeis_a349463

private def ev (n : ℤ) (z : ℤ × ℤ) := z.1 * n + z.2

private lemma up {x y : ℤ × ℤ} (h : lexLe x y) {n : ℤ} (hn : 4 ≤ n)
    (h4 : ev 4 x ≤ ev 4 y) : ev n x ≤ ev n y := by
  have hxy : x.1 ≤ y.1 := by unfold lexLe at h; omega
  unfold ev at *
  nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hn)]

private lemma plus {u v l r m e : ℤ}
    (hu : u ≤ v) (hl : l ≤ r)
    (hi : 1 ≤ u) (low : u + l + e ≤ m) (high : m ≤ v + r - e)
    (pos : 0 ≤ e) (order : v < l ∨ (u = l ∧ v = r ∧ e = 1)) :
    ∃ x : ℤ, 1 ≤ x ∧ x < m-x ∧ (u ≤ x ∧ x ≤ v) ∧ (l ≤ m-x ∧ m-x ≤ r) := by
  refine ⟨max u (m-r),?_⟩
  omega

def H1 : Prop :=
  ∀ (S : Set (ℤ × ℤ)) (a b c d : ℕ → ℤ), IsUX S → IsStd S a b c d →
  let L := fun i => (a i,b i)
  let R := fun i => (c i,d i)
  L 0 = (0,1) ∧ R 0 = (0,1) ∧ L 1 = (1,0) ∧
  ∀ i : ℕ, 2 ≤ i → ∃ u v : ℕ, u ≤ v ∧ v < i ∧
    let z : ℤ × ℤ := (0, if u = v then 1 else 0)
    lexLe (L u + L v + z) (L i) ∧ lexLe (L i) (R u + R v - z)

def H2 : Prop :=
  ∀ (S : Set (ℤ × ℤ)) (a b c d : ℕ → ℤ), IsUX S → IsStd S a b c d →
  let L := fun i => (a i,b i)
  let R := fun i => (c i,d i)
  let E := fun w : ℤ × ℤ => w.1 * 4 + w.2
  (∀ i, E (L i) ≤ E (R i) ∧ E (R i) < E (L (i+1))) ∧
  ∀ i u v : ℕ, 2 ≤ i → u ≤ v → v < i →
    let z : ℤ × ℤ := (0, if u = v then 1 else 0)
    lexLe (L u + L v + z) (L i) → lexLe (L i) (R u + R v - z) →
    E (L u + L v + z) ≤ E (L i) ∧ E (L i) ≤ E (R u + R v - z)

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → OMA.R_oeis_a349463_R1.H1 := by
  intro sym test S a b c d hs st k A D B n hn _ p _ q _ t _ m I P _ top
  let L := fun i => (a i,b i)
  let R := fun i => (c i,d i)
  obtain ⟨h0,hR,h1,pairs⟩ := sym S a b c d hs st
  obtain ⟨good,hit⟩ := test S a b c d hs st
  let l := fun i => ev n (L i)
  let r := fun i => ev n (R i)
  have len (i) : l i ≤ r i := up (st.1 i) hn (good i).1
  have gap (i) : r i < l (i+1) := by
    have g : (R i).1 ≤ (L (i+1)).1 := by
      have z := st.2.1 i
      change lexLt (R i + (0,1)) (L (i+1)) at z
      simp only [lexLt,Prod.fst_add,add_zero] at z
      omega
    have h : ev 4 (R i) < ev 4 (L (i+1)) := (good i).2
    change ev n (R i) < ev n (L (i+1))
    unfold ev at *
    nlinarith [mul_nonneg (sub_nonneg.mpr g) (sub_nonneg.mpr hn)]
  have mono : StrictMono l := strictMono_nat_of_lt_succ (fun i => (len i).trans_lt (gap i))
  have l0 : l 0 = 1 := by change ev n (L 0) = 1; change L 0 = _ at h0; rw [h0]; simp [ev]
  have r0 : r 0 = 1 := by change ev n (R 0) = 1; change R 0 = _ at hR; rw [hR]; simp [ev]
  have l1 : l 1 = n := by change ev n (L 1) = n; change L 1 = _ at h1; rw [h1]; simp [ev]
  have seed : I 1 := ⟨0,Nat.zero_le _,show l 0 ≤ 1 by omega,show 1 ≤ r 0 by omega⟩
  change m ≤ r k + 1 at top
  constructor
  · rintro (eq|eq)
    · rw [eq]; exact seed
    · have : 1 ≤ k := by
        by_contra! hk
        rw [show k = 0 by omega] at top
        omega
      exact ⟨1,this,show l 1 ≤ m by omega,show m ≤ r 1 by have := len 1; omega⟩
  rintro ⟨i,ik,lo,hi⟩
  change l i ≤ m at lo
  change m ≤ r i at hi
  by_cases zero : i = 0
  · left; rw [zero] at lo hi; omega
  right
  have ni := mono.monotone (show 1 ≤ i by omega)
  by_cases eq : m = n
  · exact Or.inl eq
  refine Or.inr ⟨by omega,?_⟩
  by_cases inner : l i < m
  · exact ⟨1,le_rfl,by omega,seed,i,ik,by change l i ≤ m-1; omega,by change m-1 ≤ r i; omega⟩
  have edge : l i = m := by omega
  have two : 2 ≤ i := by
    by_contra! h
    rw [show i=1 by omega] at edge
    omega
  obtain ⟨u,v,uv,vi,left,right⟩ := pairs i two
  obtain ⟨pl,pr⟩ := hit i u v two uv vi left right
  have sm := up left hn pl
  have bg := up right hn pr
  let e : ℤ := if u=v then 1 else 0
  have low : l u + l v + e ≤ m := by
    rw [← edge]
    change ev n (L u + L v + (0,e)) ≤ ev n (L i) at sm
    change ev n (L u) + ev n (L v) + e ≤ ev n (L i)
    simp only [ev,Prod.fst_add,Prod.snd_add] at sm ⊢
    linarith
  have high : m ≤ r u + r v - e := by
    rw [← edge]
    change ev n (L i) ≤ ev n (R u + R v - (0,e)) at bg
    change ev n (L i) ≤ ev n (R u) + ev n (R v) - e
    simp only [ev,Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add] at bg ⊢
    linarith
  have order : r u < l v ∨ (l u = l v ∧ r u = r v ∧ e = 1) := by
    rcases uv.eq_or_lt with h|h
    · right; simp [h,e]
    · exact Or.inl ((gap u).trans_le (mono.monotone h))
  have first : 1 ≤ l u := by rw [← l0]; exact mono.monotone (Nat.zero_le _)
  obtain ⟨x,x1,x2,hx,hy⟩ := plus (len u) (len v) first low high
    (by unfold e; split <;> omega) order
  exact ⟨x,x1,x2,⟨u,by omega,hx⟩,⟨v,by omega,hy⟩⟩

end OMA.R_oeis_a349463_R1_H1_R1
