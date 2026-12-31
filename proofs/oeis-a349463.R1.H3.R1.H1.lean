import OMAReductions.R_oeis_a349463_R1_H3_R1

-- Step oeis-a349463.R1.H3.R1.H1
-- Credit: @PythonProgrammer77
-- Source: https://oeis.org/A349463

/-!
# Exact multiplicities for disjoint interval sums

For the reduction by @Zihanbubu. For each ordered block pair i ≤ j,
the smaller summands form an integer interval. It contains h+1 consecutive
integers exactly when both blocks have width at least h and m is far enough
from both extreme sums. The required margin is h for distinct blocks and
2h+1 on the diagonal. Taking h = 0, 1 gives both directions of a test for
unique representation in any finite union of ordered positive intervals.
-/

namespace OMA.A349463.IntervalPairs

variable {k : ℕ} {l r : ℕ → ℤ}

lemma clip {a b c d m x : ℤ} :
    (a ≤ x ∧ x ≤ b ∧ c ≤ m-x ∧ m-x ≤ d ∧ x < m-x) ↔
      max a (m-d) ≤ x ∧ x ≤ min (min b (m-c)) ((m-1)/2) := by
  simp only [max_le_iff, le_min_iff]
  omega

/-- Exact test for a run of h+1 representations inside a given pair. -/
theorem span (sep : ∀ i j, i < j → j ≤ k → r i < l j)
    {i j : ℕ} (ij : i ≤ j) (jk : j ≤ k) (m h : ℤ) (hh : 0 ≤ h) :
    let T := fun x => l i ≤ x ∧ x ≤ r i ∧ l j ≤ m-x ∧ m-x ≤ r j ∧ x < m-x
    let δ := if i = j then 2*h+1 else h
    (∃ x, ∀ y : ℤ, x ≤ y → y ≤ x+h → T y) ↔
      l i + h ≤ r i ∧ l j + h ≤ r j ∧
      l i + l j + δ ≤ m ∧ m ≤ r i + r j - δ := by
  intro T δ
  constructor
  · rintro ⟨x,hx⟩
    have e := hx x le_rfl (by omega)
    have f := hx (x+h) (by omega) le_rfl
    unfold T at e f
    unfold δ
    split
    · subst j
      omega
    · omega
  · intro hits
    refine ⟨max (l i) (m-r j), fun y yl yr => clip.mpr ⟨yl, ?_⟩⟩
    simp only [le_min_iff]
    unfold δ at hits
    split at hits
    · subst j
      omega
    · have e := sep i j (by omega) jk
      omega

lemma same (sep : ∀ i j, i < j → j ≤ k → r i < l j)
    {i j : ℕ} (ik : i ≤ k) (jk : j ≤ k) {x : ℤ}
    (xi : l i ≤ x ∧ x ≤ r i) (xj : l j ≤ x ∧ x ≤ r j) : i = j := by
  rcases lt_trichotomy i j with h|h|h
  · have := sep i j h jk
    omega
  · exact h
  · have := sep j i h ik
    omega

theorem criterion
    (valid : ∀ i ≤ k, 1 ≤ l i ∧ l i ≤ r i)
    (sep : ∀ i j, i < j → j ≤ k → r i < l j) (m : ℤ) :
    let I := fun x => ∃ i ≤ k, l i ≤ x ∧ x ≤ r i
    let P := fun x => 1 ≤ x ∧ x < m-x ∧ I x ∧ I (m-x)
    let hit := fun i j =>
      l i + l j + (if i=j then 1 else 0) ≤ m ∧
      m ≤ r i + r j - (if i=j then 1 else 0)
    (∃! x, P x) ↔
      ∃ i j, i ≤ j ∧ j ≤ k ∧ (i = j → l i < r i) ∧ hit i j ∧
        (∀ u v, u ≤ v → v ≤ k → hit u v → u = i ∧ v = j) ∧
        (l i < r i → l j < r j →
          ¬ (l i + l j + (if i=j then 3 else 1) ≤ m ∧
            m ≤ r i + r j - (if i=j then 3 else 1))) := by
  intro I P hit
  let T := fun (i j : ℕ) (x : ℤ) =>
    l i ≤ x ∧ x ≤ r i ∧ l j ≤ m-x ∧ m-x ≤ r j ∧ x < m-x
  have realize (i j : ℕ) (ij : i ≤ j) (jk : j ≤ k) (h : hit i j) : ∃ x, T i j x := by
    obtain ⟨x,hx⟩ := (span sep ij jk m 0 le_rfl).mpr
      ⟨by simpa using (valid i (ij.trans jk)).2, by simpa using (valid j jk).2,
        by simpa [hit] using h⟩
    exact ⟨x,hx x le_rfl (by omega)⟩
  have liftP (i j : ℕ) (ij : i ≤ j) (jk : j ≤ k) (x : ℤ) (h : T i j x) : P x := by
    obtain ⟨a,b,c,d,e⟩ := h
    exact ⟨(valid i (ij.trans jk)).1.trans a,e,⟨i,ij.trans jk,a,b⟩,⟨j,jk,c,d⟩⟩
  have locate (x : ℤ) (h : P x) : ∃ i j, i ≤ j ∧ j ≤ k ∧ hit i j ∧ T i j x := by
    obtain ⟨_,e,⟨i,ik,a,b⟩,⟨j,jk,c,d⟩⟩ := h
    have ij : i ≤ j := by
      by_contra! g
      have := sep j i g ik
      omega
    refine ⟨i,j,ij,jk,?_,a,b,c,d,e⟩
    unfold hit
    split
    · subst j
      omega
    · omega
  constructor
  · rintro ⟨x,hx,unique⟩
    obtain ⟨i,j,ij,jk,hij,a,b,c,d,e⟩ := locate x hx
    refine ⟨i,j,ij,jk,?_,hij,?_,?_⟩
    · rintro rfl
      omega
    · intro u v uv vk huv
      obtain ⟨y,t⟩ := realize u v uv vk huv
      have := unique y (liftP u v uv vk y t)
      subst y
      obtain ⟨s,p,q,w,_⟩ := t
      exact ⟨same sep (uv.trans vk) (ij.trans jk) ⟨s,p⟩ ⟨a,b⟩, same sep vk jk ⟨q,w⟩ ⟨c,d⟩⟩
    · intro hi hj hmid
      obtain ⟨y,hy⟩ := (span sep ij jk m 1 (by decide)).mpr
        ⟨by omega,by omega,by simpa using hmid⟩
      have h0 := unique y (liftP i j ij jk y (hy y le_rfl (by omega)))
      have h1 := unique (y+1) (liftP i j ij jk _ (hy (y+1) (by omega) le_rfl))
      omega
  · rintro ⟨i,j,ij,jk,_,hij,honly,hmid⟩
    obtain ⟨x,hx⟩ := realize i j ij jk hij
    refine ⟨x,liftP i j ij jk x hx,?_⟩
    intro y hy
    obtain ⟨u,v,uv,vk,huv,ty⟩ := locate y hy
    obtain ⟨rfl,rfl⟩ := honly u v uv vk huv
    by_contra ne
    have run : ∃ z, ∀ t : ℤ, z ≤ t → t ≤ z+1 → T u v t := by
      refine ⟨min x y,?_⟩
      intro t ht ht'
      unfold T at *
      omega
    obtain ⟨hu,hv,hl,hr⟩ := (span sep uv vk m 1 (by decide)).mp run
    exact hmid (by omega) (by omega) (by simpa using And.intro hl hr)

end OMA.A349463.IntervalPairs

theorem OMA.solution : OMA.R_oeis_a349463_R1_H3_R1.H1 := by
  intro k l r valid sep I m P hit x hx hu
  exact (OMA.A349463.IntervalPairs.criterion valid sep m).mp ⟨x,hx,hu⟩
