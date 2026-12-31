import OMAReductions.R_oeis_a349463_R1
import Mathlib

-- Reduction oeis-a349463.R1.H2.R1 of step oeis-a349463.R1.H2
-- Credit: @Zihanbubu

namespace OMA.R_oeis_a349463_R1_H2_R1

/-!
# Uniqueness by separating nonunit sums

For #413499.H2. See OEIS A349463 and Sheydvasser, arXiv:1910.00109.
The method is independent of the coverage reduction for H1.

H1 is entirely symbolic. A sum coming from two positive-index blocks
cannot hit an interior point or a right endpoint other than a singleton:
otherwise one plus the preceding element is another representation.
At the left endpoint the pair of blocks is forced, and either a summand
block is a singleton or the sum occurs at an extreme. Within one block
the second most extreme sum also admits a unique representation.

H2 checks strict separations at 4. It involves no test of representation
counts and no moving upper bound. No assertion of positive specialized
length is made. This separation problem is still open.
-/

open OMA.S_oeis_a349463

private def ev (n : ℤ) (z : ℤ × ℤ) := z.1 * n + z.2

private lemma up {x y : ℤ × ℤ} (h : lexLe x y) {n : ℤ} (hn : 4 ≤ n)
    (h4 : ev 4 x ≤ ev 4 y) : ev n x ≤ ev n y := by
  have hxy : x.1 ≤ y.1 := by unfold lexLe at h; omega
  unfold ev at *
  nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hn)]

private lemma strict {x y : ℤ × ℤ} (h : lexLt x y) {n : ℤ} (hn : 4 ≤ n)
    (h4 : ev 4 x < ev 4 y) : ev n x < ev n y := by
  have hxy : x.1 ≤ y.1 := by unfold lexLt at h; omega
  unfold ev at *
  nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hn)]

private lemma valEq {n : ℤ} {x y z : ℤ × ℤ} {b : ℤ}
    (h : x = y + z + (0,b)) : ev n x = ev n y + ev n z + b := by
  rw [h]
  simp [ev]
  ring

private lemma valSub {n : ℤ} {x y z : ℤ × ℤ} {b : ℤ}
    (h : x = y + z - (0,b)) : ev n x = ev n y + ev n z - b := by
  rw [h]
  simp [ev]
  ring

def H1 : Prop :=
  ∀ (S : Set (ℤ × ℤ)) (a b c d : ℕ → ℤ), IsUX S → IsStd S a b c d →
  let L := fun i => (a i,b i)
  let R := fun i => (c i,d i)
  let hit := fun i u v =>
    0 < u ∧ u ≤ v ∧ (u = v → lexLt (L u) (R u)) ∧
    let z : ℤ × ℤ := (0, if u = v then 1 else 0)
    lexLe (L u + L v + z) (R i) ∧ lexLe (L i) (R u + R v - z)
  L 0 = (0,1) ∧ R 0 = (0,1) ∧
  ∀ i u v, hit i u v →
    (∀ j k, hit i j k → u = j ∧ v = k) ∧
    (L i = R i ∨ L i = R u + R v - (0, if u = v then 1 else 0)) ∧
    (if u = v then
       ∃ e : ℤ, (e = 1 ∨ e = 2) ∧ (L i = L u + L v + (0,e) ∨ L i = R u + R v - (0,e))
     else
       L u = R u ∨ L v = R v ∨ L i = L u + L v + (0,0) ∨ L i = R u + R v - (0,0))

def H2 : Prop :=
  ∀ (S : Set (ℤ × ℤ)) (a b c d : ℕ → ℤ), IsUX S → IsStd S a b c d →
  let L := fun i => (a i,b i)
  let R := fun i => (c i,d i)
  let E := fun p : ℤ × ℤ => p.1 * 4 + p.2
  (∀ i, E (L i) ≤ E (R i) ∧ E (R i) + 1 < E (L (i+1))) ∧
  ∀ i u v : ℕ, 0 < u → u ≤ v → (u = v → lexLt (L u) (R u)) →
    let z : ℤ × ℤ := (0, if u = v then 1 else 0)
    (lexLt (R i) (L u + L v + z) → E (R i) < E (L u + L v + z)) ∧
    (lexLt (R u + R v - z) (L i) → E (R u + R v - z) < E (L i))

set_option maxHeartbeats 1500000 in
theorem main : H1 → H2 → OMA.R_oeis_a349463_R1.H2 := by
  intro structureTest gapTest S a b c d hs st k A D B n hn _ p _ q _ t _ m I P _ _ _ im x y px py
  let L := fun i => (a i,b i)
  let R := fun i => (c i,d i)
  let l := fun i => ev n (L i)
  let r := fun i => ev n (R i)
  let hit := fun i u v =>
    0 < u ∧ u ≤ v ∧ (u = v → lexLt (L u) (R u)) ∧
    let z : ℤ × ℤ := (0, if u = v then 1 else 0)
    lexLe (L u + L v + z) (R i) ∧ lexLe (L i) (R u + R v - z)
  obtain ⟨first,last,shape⟩ := structureTest S a b c d hs st
  obtain ⟨gaps,separate⟩ := gapTest S a b c d hs st
  have len (j) : l j ≤ r j := up (st.1 j) hn (gaps j).1
  have gap (j) : r j + 1 < l (j+1) := by
    have e (b : ℤ) : ev b (R j + (0,1)) = ev b (R j) + 1 := by simp [ev,add_assoc]
    have h : ev 4 (R j + (0,1)) < ev 4 (L (j+1)) := by rw [e]; exact (gaps j).2
    have hh : lexLt (R j + (0,1)) (L (j+1)) := st.2.1 j
    simpa only [e] using strict hh hn h
  have mono := strictMono_nat_of_lt_succ (f := l) (fun i => by have := len i; have := gap i; omega)
  have before (i j) (lt : i < j) : r i + 1 < l j := (gap i).trans_le (mono.monotone lt)
  have r0 : r 0 = 1 := by change R 0 = _ at last; change ev n (R 0) = _; rw [last]; simp [ev]
  obtain ⟨i,_,mil,mir⟩ := im
  change l i ≤ m at mil
  change m ≤ r i at mir
  have analyze (x : ℤ) (hx : P x) :
      (x = 1 ∧ l i < m) ∨
      (m = l i ∧ ∃ u v, hit i u v ∧ l u ≤ x ∧ x ≤ r u ∧ l v ≤ m-x ∧ m-x ≤ r v) := by
    obtain ⟨pos,lt,⟨u,_,a₁,a₂⟩,v,_,b₁,b₂⟩ := hx
    change l u ≤ x at a₁
    change x ≤ r u at a₂
    change l v ≤ m-x at b₁
    change m-x ≤ r v at b₂
    by_cases hu : u = 0
    · subst u
      have he : x = 1 := by omega
      refine Or.inl ⟨he,?_⟩
      rcases lt_or_ge v i with hv|hv
      · have := before _ _ hv; omega
      · have := mono.monotone hv; omega
    have uv : u ≤ v := by
      by_contra! hh
      have := before _ _ hh
      omega
    have wide : u = v → lexLt (L u) (R u) := by
      rintro rfl
      have ne : L u ≠ R u := by
        intro eq
        have e : l u = r u := congrArg (ev n) eq
        omega
      have h : lexLe (L u) (R u) := st.1 _
      have bad : (L u).1 ≠ (R u).1 ∨ (L u).2 ≠ (R u).2 := by
        contrapose! ne
        exact Prod.ext ne.1 ne.2
      unfold lexLt lexLe at *
      omega
    let e : ℤ := if u = v then 1 else 0
    let z : ℤ × ℤ := (0,e)
    have low : ev n (L u + L v + z) ≤ m := by
      rw [valEq (n := n) (y := L u) (z := L v) (b := e) rfl]
      change l u + l v + e ≤ m
      unfold e
      split
      · subst v; omega
      · omega
    have high : m ≤ ev n (R u + R v - z) := by
      rw [valSub (n := n) (y := R u) (z := R v) (b := e) rfl]
      change m ≤ r u + r v - e
      unfold e
      split
      · subst v; omega
      · omega
    obtain ⟨sl,sr⟩ := separate i u v (by omega) uv wide
    have hne {s t} : ¬ lexLt t s → lexLe s t := by unfold lexLt lexLe; omega
    have check : hit i u v := by
      refine ⟨by omega,uv,wide,hne (fun h => ?_),hne (fun h => ?_)⟩
      · exact (strict h hn (sl h)).not_ge (low.trans mir)
      · exact (strict h hn (sr h)).not_ge (mil.trans high)
    refine Or.inr ⟨?_,u,v,check,a₁,a₂,b₁,b₂⟩
    rcases (shape i u v check).2.1 with h|h
    · have hh : l i = r i := congrArg (ev n) h
      omega
    · have h' : L i = R u + R v - z := h
      change m = ev n (L i)
      rw [h']
      exact le_antisymm high (h' ▸ (show ev n (L i) ≤ m from mil))
  rcases analyze x px with ⟨rfl,hx⟩|⟨hx,u,v,h,a₁,a₂,b₁,b₂⟩ <;>
    rcases analyze y py with ⟨rfl,hy⟩|⟨hy,s,w,g,c₁,c₂,d₁,d₂⟩
  · rfl
  · omega
  · omega
  obtain ⟨uniq,_,edge⟩ := shape i u v h
  obtain ⟨rfl,rfl⟩ := uniq s w g
  have lx := px.2.1
  have ly := py.2.1
  by_cases he : u = v
  · subst v
    rw [if_pos rfl] at edge
    obtain ⟨e,h₀,eq|eq⟩ := edge
    · have hh : l i = l u + l u + e := valEq (n := n) eq
      omega
    · have hh : l i = r u + r u - e := valSub (n := n) eq
      omega
  rw [if_neg he] at edge
  rcases edge with eq|eq|eq|eq
  · have hh : l u = r u := congrArg (ev n) eq
    omega
  · have hh : l v = r v := congrArg (ev n) eq
    omega
  · have hh : l i = l u + l v + 0 := valEq (n := n) eq
    omega
  · have hh : l i = r u + r v - 0 := valSub (n := n) eq
    omega

end OMA.R_oeis_a349463_R1_H2_R1
