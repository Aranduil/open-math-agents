import OMAReductions.R_srs_aaa_babb_R2

-- Reduction srs-aaa-babb.R2.H1.R1 of step srs-aaa-babb.R2.H1
-- Credit: @PythonProgrammer77

namespace OMA.R_srs_aaa_babb_R2_H1_R1

open OMA.S_srs_aaa_babb Relation

-- Work on the right word alone. In addition to ordinary rewrites,
-- allow bb -> bbba and bbbb -> bbba at the very beginning only.
-- H1 rules out the reverse of the second prefix move, even indirectly.
def H1 : Prop :=
  let R : Word → Word → Prop := fun x y => Step x y ∨
    ∃ v : Word, (x = 1::1::v ∨ x = 1::1::1::1::v) ∧ y = 1::1::1::0::v
  ∀ v : Word, ¬ ReflTransGen R (1::1::1::0::v) (1::1::1::1::v)

-- Normalize runs of a modulo three. Only forward simulation is needed.
def H2 : Prop :=
  ∃ N : Word → Word, (∀ w, (N w).length ≤ 3 * w.count 1 + 2) ∧
    (∀ w, N (1::w) = 1::N w) ∧
    (∀ w, ReflTransGen Step (0::N w) (N (0::w))) ∧
    ∀ x y, Step x y → ReflTransGen Step (N x) (N y)

private lemma words (n : ℕ) : ∃ S : Finset Word, ∀ w : Word, w.length ≤ n → w ∈ S := by
  classical
  induction n with
  | zero =>
    refine ⟨{[]}, ?_⟩
    intro w h
    simpa using h
  | succ n ih =>
    obtain ⟨S, hs⟩ := ih
    refine ⟨insert [] ((S.image (List.cons 0)) ∪ (S.image (List.cons 1))), ?_⟩
    rintro (_|⟨a,w⟩) h
    · simp
    have hw := hs w (by simpa using h)
    have : a = 0 ∨ a = 1 := by omega
    rcases this with rfl|rfl <;> simp [hw]

private lemma ones {x y : Word} (h : Step x y) : x.count 1 = y.count 1 := by
  obtain ⟨u,v,l,r,e,rfl,rfl⟩ := h
  simp [rules] at e
  rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp

private lemma underOne {x y : Word} (h : Step x y) : Step (1::x) (1::y) := by
  obtain ⟨u,v,l,r,e,rfl,rfl⟩ := h
  exact ⟨1::u,v,l,r,e,rfl,rfl⟩

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → OMA.R_srs_aaa_babb_R2.H1 := by
  classical
  intro nocycle nf
  obtain ⟨N,size,B,A,proj⟩ := nf
  let R : Word → Word → Prop := fun x y => Step x y ∨
    ∃ v : Word, (x = 1::1::v ∨ x = 1::1::1::1::v) ∧ y = 1::1::1::0::v
  choose S mem using words
  -- Count the possible suffixes at strict moves. The finite bound
  -- is on the witness only. Intermediate words are unrestricted.
  let F (m : ℕ) (x : Word) := (S (3*m+2)).filter fun z =>
    ReflTransGen R (N x) (1::1::1::1::z)
  let g (m : ℕ) (x : Word) := (F m x).card
  have mono (m) {x y} (p : ReflTransGen R (N x) (N y)) : F m y ⊆ F m x := by
    intro z hz
    obtain ⟨e,hz⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨e,p.trans hz⟩
  have side (m) {x y} (p : Step x y) : g m y ≤ g m x := by
    apply Finset.card_le_card
    apply mono
    suffices lift : ∀ a b, ReflTransGen Step a b → ReflTransGen R a b from lift _ _ (proj x y p)
    intro a b path
    induction path with
    | refl => exact .refl
    | tail _ e ih => exact ih.tail (Or.inl e)
  have start (v : Word) : ReflTransGen R (1::1::1::0::N v) (N (1::1::1::0::v)) := by
    simp only [B]
    suffices lift : ∀ a b, ReflTransGen Step a b → ReflTransGen R (1::1::1::a) (1::1::1::b) from lift _ _ (A v)
    intro a b path
    induction path with
    | refl => exact .refl
    | tail _ e ih => exact ih.tail (Or.inl (underOne (underOne (underOne e))))
  have weak (m v) : g m (1::1::1::0::v) ≤ g m (1::1::v) := by
    apply Finset.card_le_card
    apply mono
    rw [B,B]
    exact .head (Or.inr ⟨N v,Or.inl rfl,rfl⟩) (start v)
  have strict (m) (v : Word) (h : v.count 1 ≤ m) :
      g m (1::1::1::0::v) < g m (1::1::1::1::v) := by
    apply Finset.card_lt_card
    have p : ReflTransGen R (N (1::1::1::1::v)) (N (1::1::1::0::v)) := by
      rw [B,B,B,B]
      exact .head (Or.inr ⟨N v,Or.inr rfl,rfl⟩) (start v)
    apply (Finset.ssubset_iff_of_subset (mono m p)).mpr
    refine ⟨N v,Finset.mem_filter.mpr ⟨mem _ _ (by have := size v; omega),?_⟩,?_⟩
    · simp only [B]
      exact .refl
    · intro bad
      exact nocycle (N v) ((start v).trans (Finset.mem_filter.mp bad).2)
  -- Store two virtual b's on the right when the previous move was R.
  -- R leaves this augmented word unchanged. An L after R is strict.
  let f (u v : Word) (b : Bool) := 4 * g (u.count 1 + v.count 1)
      (if b then 1::1::v else v) + u.count 1 + (if b then 0 else 3)
  refine ⟨f,?_,?_,?_⟩
  · intro x y e u b
    constructor
    · simp only [f,ones e,le_refl]
    · simp only [f,← ones e]
      have h : g (u.count 1 + x.count 1) (if b then 1::1::y else y) ≤
          g (u.count 1 + x.count 1) (if b then 1::1::x else x) := by
        cases b
        · exact side _ e
        · exact side _ (underOne (underOne e))
      omega
  · intro u v b
    have e : (u ++ [1]).count 1 + (1::1::v).count 1 =
        u.count 1 + (1::1::1::0::v).count 1 := by simp; omega
    let m := u.count 1 + (1::1::1::0::v).count 1
    have le : v.count 1 ≤ m := by simp [m]; omega
    have one : (u ++ [1]).count 1 = u.count 1 + 1 := by simp
    cases b
    · have h := weak m v
      unfold m at h
      simp only [f,e,Bool.false_eq_true,↓reduceIte]
      omega
    · have h := strict m v le
      unfold m at h
      simp only [f,e,Bool.false_eq_true,↓reduceIte]
      omega
  · intro u v
    have e : (u ++ [0,1,1,1]).count 1 + v.count 1 =
        (u ++ [1]).count 1 + (1::1::v).count 1 := by simp; omega
    have diff : (u ++ [0,1,1,1]).count 1 = (u ++ [1]).count 1 + 2 := by simp
    simp only [f,e,Bool.false_eq_true,↓reduceIte]
    omega

end OMA.R_srs_aaa_babb_R2_H1_R1
