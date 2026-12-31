import OMAReductions.R_Erdos835_johnson_chromaticNumber_R3

-- Reduction Erdos835.johnson_chromaticNumber.R3.H3.R1 of step Erdos835.johnson_chromaticNumber.R3.H3
-- Credit: @KoukiHama

/-!
# A missing-color graph for the prime-successor cases of Erdős 835

For k = 10 or 12 a color class through a fixed (k-5)-set would give a
Steiner system S(4,5,k+5). For the known exclusions see Mendelsohn and
Hung (1972) and Östergård and Pottonen (2008). Their results enter as
the first obligation, not as imported proofs.

For the remaining k, remove points a,b and retain only the coloring of
k-sets in U. Every (k-1)-set S in U misses exactly two colors on its
extensions in U. The pairs determine the color of every block using
both removed points. Those reconstructed colors must be proper.

Build a graph with one vertex (S,i) per missing color i at S. Link the
two vertices at each S, and link occurrences of the same color at
adjacent sets. The point that restores the color (a or b) switches on
every edge. Thus an odd closed walk is a finite obstruction involving
only the retained data. H2 asks for this obstruction and remains open.
-/

namespace OMA.R_Erdos835_johnson_chromaticNumber_R3_H3_R1

open Finset SimpleGraph

lemma distinct {k : ℕ}
    (C : Finset (Fin (2*k)) → Fin (k+1))
    (proper : ∀ S T, S.card = k → T.card = k → (S ∩ T).card+1 = k → C S ≠ C T)
    {S : Finset (Fin (2*k))} (sz : S.card+1 = k) {x y : Fin (2*k)}
    (xn : x ∉ S) (yn : y ∉ S) (ne : x ≠ y) : C (insert x S) ≠ C (insert y S) := by
  have meet : insert x S ∩ insert y S = S := by ext j; simp; grind
  exact proper _ _ (by rw [card_insert_of_notMem xn]; exact sz)
    (by rw [card_insert_of_notMem yn]; exact sz) (by rw [meet]; exact sz)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d2b74877b70139864c2123b58ce7d919eaa55670/reductions/Erdos835.johnson_chromaticNumber.R2.H1.R2.lean#L283-L314 (via LTS Wiki)
-- Adapted from the star_colors bijection by @ordinarybob.
lemma star {k : ℕ}
    (C : Finset (Fin (2*k)) → Fin (k+1))
    (proper : ∀ S T, S.card = k → T.card = k → (S ∩ T).card+1 = k → C S ≠ C T)
    {S : Finset (Fin (2*k))} (sz : S.card+1 = k) (i : Fin (k+1)) :
    ∃ x, x ∉ S ∧ C (insert x S) = i := by
  let R := Sᶜ
  have rs : R.card = k+1 := by
    unfold R
    rw [card_compl,Fintype.card_fin]
    omega
  let f (x : R) := C (insert x.val S)
  have inj : Function.Injective f := by
    intro x y e
    by_contra ne
    exact distinct C proper sz (mem_compl.mp x.property) (mem_compl.mp y.property)
      (fun h => ne (Subtype.ext h)) e
  have bij := (Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,by simp [rs]⟩
  obtain ⟨x,hx⟩ := bij.2 i
  exact ⟨x.val,mem_compl.mp x.property,hx⟩

lemma pair_info {k : ℕ}
    (C : Finset (Fin (2*k)) → Fin (k+1))
    (proper : ∀ S T, S.card = k → T.card = k → (S ∩ T).card+1 = k → C S ≠ C T)
    {a b : Fin (2*k)} {U : Finset (Fin (2*k))} (ab : a ≠ b)
    (hu : ∀ x, x ∈ U ↔ x ≠ a ∧ x ≠ b) :
    let miss := fun (S : Finset (Fin (2*k))) (i : Fin (k+1)) =>
      S ⊆ U ∧ S.card+1 = k ∧ ∀ x ∈ U \ S, C (insert x S) ≠ i
    ∀ S ⊆ U, S.card+1 = k →
      C (insert a S) ≠ C (insert b S) ∧
      ∀ i, miss S i ↔ C (insert a S) = i ∨ C (insert b S) = i := by
  intro miss S sub sz
  have na : a ∉ S := fun h => ((hu a).mp (sub h)).1 rfl
  have nb : b ∉ S := fun h => ((hu b).mp (sub h)).2 rfl
  refine ⟨distinct C proper sz na nb ab, fun i => ⟨?_,?_⟩⟩
  · intro hm
    obtain ⟨x,xn,hx⟩ := star C proper sz i
    by_cases xa : x = a
    · exact Or.inl (xa ▸ hx)
    by_cases xb : x = b
    · exact Or.inr (xb ▸ hx)
    exact (hm.2.2 x (mem_sdiff.mpr ⟨(hu x).mpr ⟨xa,xb⟩,xn⟩) hx).elim
  · intro h
    refine ⟨sub,sz,?_⟩
    intro x hX
    obtain ⟨xu,xn⟩ := mem_sdiff.mp hX
    obtain ⟨xa,xb⟩ := (hu x).mp xu
    rcases h with h | h
    · rw [← h]
      exact distinct C proper sz xn na xa
    · rw [← h]
      exact distinct C proper sz xn nb xb

lemma different_side {k : ℕ}
    (C : Finset (Fin (2*k)) → Fin (k+1))
    (proper : ∀ S T, S.card = k → T.card = k → (S ∩ T).card+1 = k → C S ≠ C T)
    {x : Fin (2*k)} {S T : Finset (Fin (2*k))} (sz : S.card+1 = k) (tz : T.card+1 = k)
    (xn : x ∉ S) (yn : x ∉ T) (adj : (S ∩ T).card+2 = k) :
    C (insert x S) ≠ C (insert x T) := by
  apply proper
  · rw [card_insert_of_notMem xn,sz]
  · rw [card_insert_of_notMem yn,tz]
  · have e : insert x S ∩ insert x T = insert x (S ∩ T) := by ext z; simp; tauto
    rw [e,card_insert_of_notMem (fun h => xn (mem_inter.mp h).1)]
    omega

/-- Around a (k-2)-set the one color absent from all the missing pairs is
recovered without giving the coloring on any deleted vertex. -/
lemma recovery {k : ℕ}
    (C : Finset (Fin (2*k)) → Fin (k+1))
    (proper : ∀ S T, S.card = k → T.card = k → (S ∩ T).card+1 = k → C S ≠ C T)
    {a b : Fin (2*k)} {U : Finset (Fin (2*k))} (ab : a ≠ b)
    (hu : ∀ x, x ∈ U ↔ x ≠ a ∧ x ≠ b) :
    let miss := fun (S : Finset (Fin (2*k))) (i : Fin (k+1)) =>
      S ⊆ U ∧ S.card+1 = k ∧ ∀ x ∈ U \ S, C (insert x S) ≠ i
    ∀ D ⊆ U, D.card+2 = k →
      (∀ x ∈ U \ D, ¬ miss (insert x D) (C (insert b (insert a D)))) ∧
      ∀ j, (∀ x ∈ U \ D, ¬ miss (insert x D) j) → j = C (insert b (insert a D)) := by
  intro miss D sub sz
  have na : a ∉ D := fun h => ((hu a).mp (sub h)).1 rfl
  have nb : b ∉ D := fun h => ((hu b).mp (sub h)).2 rfl
  have sa : (insert a D).card+1 = k := by rw [card_insert_of_notMem na]; omega
  have sb : (insert b D).card+1 = k := by rw [card_insert_of_notMem nb]; omega
  have info := pair_info C proper ab hu
  constructor
  · intro x hX h
    obtain ⟨xu,xn⟩ := mem_sdiff.mp hX
    obtain ⟨xa,xb⟩ := (hu x).mp xu
    have xa' : x ∉ insert a D := by simp [xa,xn]
    have xb' : x ∉ insert b D := by simp [xb,xn]
    have sub' := h.1
    have sz' := h.2.1
    rcases ((info _ sub' sz').2 _).mp h with e | e
    · rw [insert_comm a x] at e
      exact distinct C proper sa xa' (by simp [ab.symm,nb]) xb e
    · rw [insert_comm b x, insert_comm b a] at e
      exact distinct C proper sb xb' (by simp [ab,na]) xa e
  · intro j hj
    obtain ⟨x,hx,eq⟩ := star C proper sa j
    have xa : x ≠ a := fun e => hx (by rw [e]; exact mem_insert_self _ _)
    have xn : x ∉ D := fun h => hx (mem_insert_of_mem h)
    by_cases xb : x = b
    · subst x
      exact eq.symm
    have xu := (hu x).mpr ⟨xa,xb⟩
    apply False.elim
    apply hj x (mem_sdiff.mpr ⟨xu,xn⟩)
    have s : insert x D ⊆ U := insert_subset xu sub
    have l : (insert x D).card+1 = k := by rw [card_insert_of_notMem xn]; omega
    apply ((info _ s l).2 j).mpr
    exact Or.inl (by rw [insert_comm a x]; exact eq)

lemma odd_flip {V : Type*} (P : V → Prop) (f : ℕ → V)
    (n : ℕ) (odd : Odd n) (loop : f 0 = f n)
    (step : ∀ t, t < n → (P (f (t+1)) ↔ ¬ P (f t))) : False := by
  obtain ⟨m,rfl⟩ := odd
  have h (i : ℕ) (hi : i ≤ m) : P (f (2*i)) ↔ P (f 0) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [show 2*(i+1) = 2*i+1+1 by omega, step _ (by omega),step _ (by omega),
        not_not]
      exact ih (by omega)
  have z := step (2*m) (by omega)
  rw [← loop,h m le_rfl] at z
  exact not_iff_self z.symm

lemma reconstructed_proper {k : ℕ}
    (C : Finset (Fin (2*k)) → Fin (k+1))
    (proper : ∀ S T, S.card = k → T.card = k → (S ∩ T).card+1 = k → C S ≠ C T)
    {a b : Fin (2*k)} {U : Finset (Fin (2*k))} (ab : a ≠ b)
    (hu : ∀ x, x ∈ U ↔ x ≠ a ∧ x ≠ b) :
    let miss := fun (S : Finset (Fin (2*k))) (i : Fin (k+1)) =>
      S ⊆ U ∧ S.card+1 = k ∧ ∀ x ∈ U \ S, C (insert x S) ≠ i
    let absent := fun (D : Finset (Fin (2*k))) (j : Fin (k+1)) =>
      ∀ x ∈ U \ D, ¬ miss (insert x D) j
    ∀ D ⊆ U, ∀ E ⊆ U, D.card+2 = k → E.card+2 = k → (D ∩ E).card+3 = k →
      ∀ j, absent D j → ¬ absent E j := by
  intro miss absent D sd E se dz ez adj j hD hE
  have recov := recovery C proper ab hu
  have cd := (recov D sd dz).2 j hD
  have ce := (recov E se ez).2 j hE
  have ad : a ∉ D := fun h => ((hu _).mp (sd h)).1 rfl
  have ae : a ∉ E := fun h => ((hu _).mp (se h)).1 rfl
  have bd : b ∉ D := fun h => ((hu _).mp (sd h)).2 rfl
  have be : b ∉ E := fun h => ((hu _).mp (se h)).2 rfl
  have common : insert a D ∩ insert a E = insert a (D ∩ E) := by ext z; simp; tauto
  apply different_side C proper (x := b) (S := insert a D) (T := insert a E)
    (by rw [card_insert_of_notMem ad]; omega)
    (by rw [card_insert_of_notMem ae]; omega)
    (by simp [ab.symm,bd]) (by simp [ab.symm,be]) _ (cd.symm.trans ce)
  rw [common,card_insert_of_notMem (fun h => ad (mem_inter.mp h).1)]
  omega

lemma opposite {k : ℕ}
    (C : Finset (Fin (2*k)) → Fin (k+1))
    (proper : ∀ S T, S.card = k → T.card = k → (S ∩ T).card+1 = k → C S ≠ C T)
    {a b : Fin (2*k)} {U : Finset (Fin (2*k))} (ab : a ≠ b)
    (hu : ∀ x, x ∈ U ↔ x ≠ a ∧ x ≠ b) :
    let miss := fun (S : Finset (Fin (2*k))) (i : Fin (k+1)) =>
      S ⊆ U ∧ S.card+1 = k ∧ ∀ x ∈ U \ S, C (insert x S) ≠ i
    let link := fun (s t : Finset (Fin (2*k)) × Fin (k+1)) =>
      miss s.1 s.2 ∧ miss t.1 t.2 ∧
        ((s.1 = t.1 ∧ s.2 ≠ t.2) ∨ (s.2 = t.2 ∧ (s.1 ∩ t.1).card+2 = k))
    ∀ s t, link s t → (C (insert a t.1) = t.2 ↔ ¬ C (insert a s.1) = s.2) := by
  intro miss link s t h
  rcases s with ⟨S,i⟩
  rcases t with ⟨T,j⟩
  change miss S i ∧ miss T j ∧ ((S = T ∧ i ≠ j) ∨ (i = j ∧ (S ∩ T).card+2 = k)) at h
  change C (insert a T) = j ↔ ¬ C (insert a S) = i
  obtain ⟨m,n,e⟩ := h
  have info := pair_info C proper ab hu
  have is := ((info _ m.1 m.2.1).2 i).mp m
  have jt := ((info _ n.1 n.2.1).2 j).mp n
  rcases e with ⟨rfl,ne⟩ | ⟨rfl,adj⟩
  · constructor
    · exact fun a1 a2 => ne (a2.symm.trans a1)
    · intro na
      exact jt.resolve_right (fun h => ne ((is.resolve_left na).symm.trans h))
  · have aD : C (insert a S) ≠ C (insert a T) :=
      different_side C proper m.2.1 n.2.1
        (fun h => ((hu a).mp (m.1 h)).1 rfl) (fun h => ((hu a).mp (n.1 h)).1 rfl) adj
    have bD : C (insert b S) ≠ C (insert b T) :=
      different_side C proper m.2.1 n.2.1
        (fun h => ((hu b).mp (m.1 h)).2 rfl) (fun h => ((hu b).mp (n.1 h)).2 rfl) adj
    constructor
    · exact fun h₁ h₂ => aD (h₂.trans h₁.symm)
    · exact fun na => jt.resolve_right (fun h => bD ((is.resolve_left na).trans h.symm))

/-- Fix k-5 points. The blocks of a single color through them give an
S(4,5,k+5) on the remaining points. -/
lemma derive_five {k : ℕ} (hk : 5 ≤ k)
    (C : Finset (Fin (2*k)) → Fin (k+1))
    (proper : ∀ S T, S.card = k → T.card = k → (S ∩ T).card+1 = k → C S ≠ C T) :
    ∃ V : Finset (Fin (2*k)), V.card = k+5 ∧
      ∃ F : Finset (Finset (Fin (2*k))),
        (∀ B ∈ F, B ⊆ V ∧ B.card = 5) ∧
        ∀ W ⊆ V, W.card = 4 → ∃! B, B ∈ F ∧ W ⊆ B := by
  have card : k-5 ≤ (univ : Finset (Fin (2*k))).card := by simp; omega
  obtain ⟨R,_,rz⟩ := exists_subset_card_eq card
  let V := Rᶜ
  let F := (V.powersetCard 5).filter fun B => C (R ∪ B) = 0
  have vz : V.card = k+5 := by
    unfold V
    rw [card_compl,Fintype.card_fin,rz]
    omega
  refine ⟨V,vz,F,fun _ h => mem_powersetCard.mp (mem_filter.mp h).1,?_⟩
  intro W sub wz
  have dis : Disjoint R W :=
    disjoint_left.mpr fun x xr xw => (mem_compl.mp (sub xw)) xr
  have sz : (R ∪ W).card+1 = k := by rw [card_union_of_disjoint dis,rz,wz]; omega
  obtain ⟨x,hx,xc⟩ := star C proper sz 0
  have xr : x ∉ R := fun e => hx (mem_union_left _ e)
  have xw : x ∉ W := fun e => hx (mem_union_right _ e)
  refine ⟨insert x W,⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset
    (mem_compl.mpr xr) sub,by rw [card_insert_of_notMem xw,wz]⟩,?_⟩,subset_insert _ _⟩,?_⟩
  · rwa [union_insert]
  · rintro B ⟨hB,wb⟩
    obtain ⟨bc,bc0⟩ := mem_filter.mp hB
    obtain ⟨bv,bz⟩ := mem_powersetCard.mp bc
    have nsub : ¬ B ⊆ W := fun h => by have := card_le_card h; omega
    obtain ⟨y,yb,yw⟩ := not_subset.mp nsub
    have yr : y ∉ R := mem_compl.mp (bv yb)
    have yout : y ∉ R ∪ W := fun h => (mem_union.mp h).elim yr yw
    have e : insert y W = B := eq_of_subset_of_card_le (insert_subset yb wb)
      (by rw [card_insert_of_notMem yw,wz,bz])
    rw [← e,union_insert] at bc0
    have yx : y = x := by
      by_contra ne
      exact distinct C proper sz yout hx ne (bc0.trans xc.symm)
    rw [←e,yx]

/-- The two finite exclusions are the classical nonexistence results for
Steiner systems S(4,5,15) and S(4,5,17), on an arbitrary labeled ground set. -/
def H1 : Prop := ∀ k : ℕ, (k = 10 ∨ k = 12) →
    ∀ V : Finset (Fin (2*k)), V.card = k+5 →
    ¬ ∃ F : Finset (Finset (Fin (2*k))),
      (∀ B ∈ F, B ⊆ V ∧ B.card = 5) ∧
      ∀ W ⊆ V, W.card = 4 → ∃! B, B ∈ F ∧ W ⊆ B

/-- All input data below are read off from C on the k-subsets of U alone.
The finite witness is an odd closed walk in a graph on missing incidences. -/
def H2 : Prop := ∀ k : ℕ, 16 ≤ k → Even k → (k+1).Prime →
    ∀ U : Finset (Fin (2*k)), U.card+2 = 2*k →
    ∀ C : Finset (Fin (2*k)) → Fin (k+1),
    (∀ S ⊆ U, ∀ T ⊆ U, S.card = k → T.card = k → (S ∩ T).card+1 = k → C S ≠ C T) →
    let miss := fun (S : Finset (Fin (2*k))) (i : Fin (k+1)) =>
      S ⊆ U ∧ S.card+1 = k ∧ ∀ x ∈ U \ S, C (insert x S) ≠ i
    let absent := fun (D : Finset (Fin (2*k))) (j : Fin (k+1)) =>
      ∀ x ∈ U \ D, ¬ miss (insert x D) j
    let link := fun (s t : Finset (Fin (2*k)) × Fin (k+1)) =>
      miss s.1 s.2 ∧ miss t.1 t.2 ∧
        ((s.1 = t.1 ∧ s.2 ≠ t.2) ∨ (s.2 = t.2 ∧ (s.1 ∩ t.1).card+2 = k))
    (∀ S ⊆ U, S.card+1 = k → ∃ i j, i ≠ j ∧ ∀ t, miss S t ↔ i = t ∨ j = t) →
    (∀ D ⊆ U, D.card+2 = k → ∃! j, absent D j) →
    (∀ D ⊆ U, ∀ E ⊆ U, D.card+2 = k → E.card+2 = k → (D ∩ E).card+3 = k →
      ∀ j, absent D j → ¬ absent E j) →
    ∃ n : ℕ, Odd n ∧ ∃ f : ℕ → Finset (Fin (2*k)) × Fin (k+1),
      f 0 = f n ∧ ∀ t < n, link (f t) (f (t+1))

theorem main : H1 → H2 → OMA.R_Erdos835_johnson_chromaticNumber_R3.H3 := by
  intro small cycle k hk even prime
  change ((k + 2 : ℕ) : ℕ∞) ≤ J(2 * k, k).chromaticNumber
  rw [SimpleGraph.le_chromaticNumber_iff_colorable]
  intro m hm
  by_contra hlt
  obtain ⟨c⟩ := hm.mono (show m ≤ k+1 by omega)
  let C : Finset (Fin (2*k)) → Fin (k+1) :=
    fun S => if h : S.card = k then c ⟨S,h⟩ else 0
  have proper : ∀ S T, S.card = k → T.card = k → (S ∩ T).card+1 = k → C S ≠ C T := by
    intro S T sz tz adj
    simp only [C, dif_pos sz, dif_pos tz]
    exact c.valid (show J(2*k,k).Adj ⟨S,sz⟩ ⟨T,tz⟩ by rw [johnson_adj]; exact adj)
  let a : Fin (2*k) := ⟨0,by omega⟩
  let b : Fin (2*k) := ⟨1,by omega⟩
  have ab : a ≠ b := fun h => (by decide : (0 : ℕ) ≠ 1) (congrArg Fin.val h)
  let U : Finset (Fin (2*k)) := ({a,b} : Finset (Fin (2*k)))ᶜ
  have hu (x) : x ∈ U ↔ x ≠ a ∧ x ≠ b := by simp [U]
  have card : U.card+2 = 2*k := by
    unfold U
    rw [card_compl,Fintype.card_fin,card_insert_of_notMem (by simp [ab]),card_singleton]
    omega
  have valid : ∀ S ⊆ U, ∀ T ⊆ U, S.card = k → T.card = k →
      (S ∩ T).card+1 = k → C S ≠ C T :=
    fun S _ T _ => proper S T
  by_cases short : k = 10 ∨ k = 12
  · obtain ⟨V,vz,h⟩ := derive_five (by omega) C proper
    exact small k short V vz h
  have big : 16 ≤ k := by
    obtain ⟨u,hu'⟩ := even
    by_contra h
    have e : k = 14 := by omega
    rw [e] at prime
    exact (by decide : ¬ Nat.Prime (14+1)) prime
  obtain ⟨n,odd,f,loop,walk⟩ := cycle k big even prime U card C valid
    (fun S sub sz => by
      have h := pair_info C proper ab hu S sub sz
      exact ⟨_,_,h.1,h.2⟩)
    (fun D sub sz => by
      have h := recovery C proper ab hu D sub sz
      exact ⟨_,h.1,h.2⟩)
    (reconstructed_proper C proper ab hu)
  exact odd_flip (fun z => C (insert a z.1) = z.2) f n odd loop
    (fun t ht => opposite C proper ab hu _ _ (walk t ht))

end OMA.R_Erdos835_johnson_chromaticNumber_R3_H3_R1
