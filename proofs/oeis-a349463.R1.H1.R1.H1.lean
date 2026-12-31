import OMAReductions.R_oeis_a349463_R1_H1_R1
-- Credit: @PythonProgrammer77
-- Source: https://oeis.org/A349463
-- The ordered-group step of the endpoint reduction by @Zihanbubu.

open OMA.S_oeis_a349463

namespace UlamLeft

abbrev P := ℤ × ℤ

def Blocks (S : Set P) (L R : ℕ → P) : Prop :=
  (∀ i, lexLe (L i) (R i)) ∧
  (∀ i, lexLt (R i + (0,1)) (L (i+1))) ∧
  S = ⋃ i, Icc' (L i) (R i)

variable {S : Set P} {L R : ℕ → P} {x y z : P} {i j : ℕ}

lemma bounds (h : Blocks S L R) (x : P) :
    x ∈ S ↔ ∃ i, lexLe (L i) x ∧ lexLe x (R i) := by
  rw [h.2.2,Set.mem_iUnion]
  rfl

lemma left (h : Blocks S L R) (i : ℕ) : L i ∈ S :=
  (bounds h _).mpr ⟨i,by simp [lexLe],h.1 i⟩

lemma sepn (h : Blocks S L R) (hij : i < j) : lexLt (R i) (L j) := by
  induction j with
  | zero => omega
  | succ j ih =>
    have g := h.2.1 j
    obtain hl | rfl := Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hij)
    · have f := ih hl
      have e := h.1 j
      simp only [lexLe,lexLt,Prod.fst_add,Prod.snd_add] at e f g ⊢
      omega
    · simp only [lexLt,Prod.fst_add,Prod.snd_add] at g ⊢
      omega

lemma rising (h : Blocks S L R) (hij : i ≤ j) : lexLe (L i) (L j) := by
  obtain hlt | rfl := Nat.lt_or_eq_of_le hij
  · have g := sepn h hlt
    have f := h.1 i
    unfold lexLt at g
    unfold lexLe at *
    omega
  · simp [lexLe]

lemma pos (hs : IsUX S) (hx : x ∈ S) : lexLe (0,1) x := by
  have g := hs.2.2.1 x hx
  simp only [lexLe,lexLt,Prod.ext_iff] at g ⊢
  omega

lemma starts (hs : IsUX S) (h : Blocks S L R) :
    L 0 = (0,1) ∧ R 0 = (0,1) ∧ L 1 = (1,0) := by
  have l0 : L 0 = (0,1) := by
    obtain ⟨i,hi,_⟩ := (bounds h _).mp hs.1
    have hm := rising h (Nat.zero_le i)
    have hp := pos hs (left h 0)
    simp only [lexLe,Prod.ext_iff] at hi hm hp ⊢
    omega
  have r0 : R 0 = (0,1) := by
    have hr := h.1 0
    rw [l0] at hr
    by_contra hn
    have h2 : ((0,2) : P) ∈ S := by
      refine (bounds h _).mpr ⟨0,?_,?_⟩
      · rw [l0]; norm_num [lexLe]
      · simp only [lexLe,Prod.ext_iff] at hn hr ⊢
        omega
    have he := hs.2.2.1 _ h2
    norm_num [lexLt] at he
  have l1 : L 1 = (1,0) := by
    obtain ⟨j,hj,hj'⟩ := (bounds h _).mp hs.2.1
    have hj1 : 1 ≤ j := by
      by_contra! hn
      have he : j = 0 := by omega
      rw [he,r0] at hj'
      norm_num [lexLe] at hj'
    have hr := rising h hj1
    have hg := sepn h (show 0 < 1 by decide)
    rw [r0] at hg
    have hp := hs.2.2.1 _ (left h 1)
    simp only [Prod.ext_iff,lexLe,lexLt] at hp hg hj hr ⊢
    omega
  exact ⟨l0,r0,l1⟩

lemma unique_pair (hx : Rep1 S x) :
    ∃ y z, y ∈ S ∧ z ∈ S ∧ lexLt y z ∧ y+z=x ∧
      ∀ y' z' : P, y' ∈ S → z' ∈ S → lexLt y' z' → y'+z'=x → y'=y := by
  obtain ⟨⟨y,z⟩,he⟩ := Set.ncard_eq_one.mp hx
  have hm : y ∈ S ∧ z ∈ S ∧ lexLt y z ∧ y+z=x := by
    have ht := Set.mem_singleton (y,z)
    rw [← he] at ht
    exact ht
  refine ⟨y,z,hm.1,hm.2.1,hm.2.2.1,hm.2.2.2,?_⟩
  intro y' z' hy hz hl ha
  have ht : (y',z') ∈ ({(y,z)} : Set (P × P)) := by
    rw [← he]
    exact ⟨hy,hz,hl,ha⟩
  exact congrArg Prod.fst (Set.mem_singleton_iff.mp ht)

/-- In a unique representation one summand is on the outer boundary of its block.
Otherwise moving them apart by a unit gives another representation. -/
lemma boundary (h : Blocks S L R)
    (hy : lexLe (L i) y ∧ lexLe y (R i)) (hz : lexLe (L j) z ∧ lexLe z (R j))
    (hlt : lexLt y z) (hsum : y+z=x)
    (hu : ∀ y' z' : P, y' ∈ S → z' ∈ S → lexLt y' z' → y'+z'=x → y'=y) :
    y = L i ∨ z = R j := by
  by_contra! bad
  let y' : P := (y.1,y.2-1)
  let z' : P := (z.1,z.2+1)
  have hy' : y' ∈ S := by
    apply (bounds h _).mpr
    refine ⟨i,?_⟩
    have ne := bad.1
    simp only [y',lexLe,ne_eq,Prod.ext_iff] at hy ne ⊢
    omega
  have hz' : z' ∈ S := by
    apply (bounds h _).mpr
    refine ⟨j,?_⟩
    have ne := bad.2
    simp only [z',lexLe,ne_eq,Prod.ext_iff] at hz ne ⊢
    omega
  have hl : lexLt y' z' := by
    simp only [lexLt,y',z'] at hlt ⊢
    omega
  have he : y'+z'=x := by
    rw [← hsum]
    apply Prod.ext
    · rfl
    simp only [Prod.snd_add,y',z']
    omega
  have hf := congrArg Prod.snd (hu y' z' hy' hz' hl he)
  simp [y'] at hf

lemma earlier (hs : IsUX S) (h : Blocks S L R) (hi : 2 ≤ i) :
    ∃ u v : ℕ, u ≤ v ∧ v < i ∧
      ∃ y z : P, (lexLe (L u) y ∧ lexLe y (R u)) ∧ (lexLe (L v) z ∧ lexLe z (R v)) ∧
        lexLt y z ∧ y+z=L i ∧ (y = L u ∨ z = R v) := by
  have hl : lexLt (1,0) (L i) := by
    have h1 := (starts hs h).2.2
    have hw := h.1 1
    rw [h1] at hw
    have hg := sepn h (show 1 < i by omega)
    unfold lexLe at hw
    unfold lexLt at hg ⊢
    omega
  obtain ⟨_,_,_,hr,_⟩ := (hs.2.2.2.2 (L i) hl).mp (left h i)
  obtain ⟨y,z,hy,hz,hlt,he,hu⟩ := unique_pair hr
  obtain ⟨u,huy⟩ := (bounds h _).mp hy
  obtain ⟨v,hvz⟩ := (bounds h _).mp hz
  have huv : u ≤ v := by
    by_contra! hrev
    have hv := sepn h hrev
    simp only [lexLe,lexLt] at hv huy hvz hlt
    omega
  have hvi : v < i := by
    by_contra! hrev
    have hv := rising h hrev
    have hp := pos hs hy
    simp only [lexLe,Prod.ext_iff,Prod.fst_add,Prod.snd_add] at he hp hv hvz
    omega
  exact ⟨u,v,huv,hvi,y,z,huy,hvz,hlt,he,boundary h huy hvz hlt he hu⟩

lemma margins
    (hy : lexLe (L i) y ∧ lexLe y (R i)) (hz : lexLe (L j) z ∧ lexLe z (R j))
    (hlt : lexLt y z) :
    let d : P := (0, if i = j then 1 else 0)
    lexLe (L i + L j + d) (y+z) ∧ lexLe (y+z) (R i + R j - d) := by
  by_cases he : i = j
  · subst j
    simp only [if_true,lexLe,lexLt,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub] at hy hz hlt ⊢
    omega
  · simp only [if_neg he,lexLe,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub] at hy hz ⊢
    omega

end UlamLeft

open UlamLeft

theorem OMA.solution : OMA.R_oeis_a349463_R1_H1_R1.H1 := by
  intro S a b c d hs st L R
  have h : Blocks S L R := st
  obtain ⟨hl,hr,h1⟩ := starts hs h
  refine ⟨hl,hr,h1,?_⟩
  intro i hi
  obtain ⟨u,v,huv,hvi,y,z,hy,hz,hlt,he,_⟩ := earlier hs h hi
  refine ⟨u,v,huv,hvi,?_⟩
  rw [← he]
  exact margins hy hz hlt
