import OMAReductions.R_Constant6a_c6a_eq_half_R2
import Mathlib

-- Credit: @Qwert-ly

/-! Reduce the critical cover case to transitive template placements and
asymptotic abundance for sparse uniform hypergraphs. -/

namespace OMA.R_Constant6a_c6a_eq_half_R2_H2_R1

/- Given a template using every letter, place copies sparsely and transitively.
On most words, every site belongs to some copy matching the word throughout.
The sites outside a fixed site in copies through it are disjoint, so matching
can be estimated by independent trials followed by a union bound. -/
def H1 : Prop :=
  ∀ (J B : Type) [Fintype J] [Fintype B], 2 ≤ Fintype.card B →
    ∀ a : J → B, Function.Surjective a →
    ∀ k : ℕ, 2 ≤ k → ∃ b : ℕ, 1 ≤ b ∧ ∀ m : ℕ,
    ∃ (X I : Type) (_ : Fintype X) (_ : Fintype I) (_ : DecidableEq X) (p : I → J → X),
      m ≤ Fintype.card X ∧
      Fintype.card I ≤ b * Fintype.card X * Nat.log 2 (Fintype.card X) ∧
      (∀ i, Function.Injective (p i)) ∧
      (∀ x j, ∃ i l, i ≠ l ∧ p i j = x ∧ p l j = x) ∧
      (∀ i l, i ≠ l → ∃ x, ∀ j t, p i j = p l t → p i j = x) ∧
      (∀ i l, ∃ (σ : Equiv.Perm X) (τ : Equiv.Perm I),
        τ i = l ∧ ∀ r j, σ (p r j) = p (τ r) j) ∧
      ∃ W : Finset (X → B),
        (k - 1) * Fintype.card (X → B) ≤ k * W.card ∧
        ∀ w ∈ W, ∀ x, ∃ i, (∃ j, p i j = x) ∧ ∀ j, w (p i j) = a j

/- Asymptotic abundance for sparse uniform hypergraphs. Edges are indexed
by I. The two small exceptional sets bound pairwise intersections and the
number of neighbours with repeated co-occurrence, respectively. -/
def H2 : Prop :=
  ∀ R b k : ℕ, 2 ≤ R → 1 ≤ b → 2 ≤ k → ∃ m : ℕ,
    ∀ (V I : Type) [Fintype V] [Fintype I] [DecidableEq V],
    m ≤ Fintype.card V →
    Fintype.card I ≤ b * Fintype.card V * Nat.log 2 (Fintype.card V) →
    ∀ E : I → Finset V, (∀ i, (E i).card = R) →
    (∀ z, ∃ i, z ∈ E i) →
    (∀ z y, (∀ i, z ∈ E i ↔ y ∈ E i) → z = y) →
    (∀ i l, ∃ (σ : Equiv.Perm V) (τ : Equiv.Perm I),
      τ i = l ∧ ∀ r z, z ∈ E r ↔ σ z ∈ E (τ r)) →
    (∀ i l, i ≠ l → ∃ S : Finset V, S.card ≤ Nat.log 2 R ∧
      ∀ z, z ∈ E i → z ∈ E l → z ∈ S) →
    (∀ z, ∃ S : Finset V, S.card ≤ Nat.log 2 R ∧
      ∀ i l, i ≠ l → z ∈ E i → z ∈ E l →
        ∀ y, y ∈ E i → y ∈ E l → y ∈ S) →
    let U := (Finset.univ : Finset I).powerset.image (fun T => T.biUnion E)
    ∃ z, (k - 1) * U.card ≤ 2 * k * (U.filter (fun Y => z ∈ Y)).card

open Finset

private lemma numerical {k n f u w g t : ℕ}
    (hk : k = 2 * n) (hn : 2 ≤ n) (ht : 0 < t)
    (hw : (k - 1) * t ≤ k * w) (hu : w ≤ u)
    (hg : (k - 1) * u ≤ 2 * k * g) (hf : g * n ≤ f * t) :
    n ≤ 2 * f := by
  by_contra! h
  have bound : (k - 1) * (k - 1) * t * n ≤ k * k * (2 * f) * t := by
    calc
      _ = (k - 1) * ((k - 1) * t) * n := by ring
      _ ≤ (k - 1) * (k * u) * n :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (hw.trans (Nat.mul_le_mul_left _ hu)))
      _ = k * ((k - 1) * u) * n := by ring
      _ ≤ k * (2 * k * g) * n := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hg)
      _ = 2 * k * k * (g * n) := by ring
      _ ≤ 2 * k * k * (f * t) := Nat.mul_le_mul_left _ hf
      _ = _ := by ring
  rw [mul_right_comm _ t n] at bound
  have hle := Nat.le_of_mul_le_mul_right bound ht
  have eq : (k - 1) * (k - 1) * n = k * k * (n - 1) + n := by
    rw [hk]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    rw [show 2 * m.succ - 1 = 2 * m + 1 by omega, Nat.succ_sub_one, Nat.succ_eq_add_one]
    ring
  have := Nat.mul_le_mul_left (k * k) (show 2 * f ≤ n - 1 by omega)
  omega

-- Swapping the letter at x with an extra free letter counts a cylinder
-- without division, even when the set of permitted letters is empty.
private lemma cylinder {X B : Type} [Fintype X] [Fintype B] [DecidableEq X]
    (x : X) (F : Finset B) (Y : Finset (X → B)) (h : ∀ w ∈ Y, w x ∈ F) :
    Y.card * Fintype.card B ≤ F.card * Fintype.card (X → B) := by
  classical
  rw [← card_univ, ← card_univ, ← card_product, ← card_product]
  let swap : (X → B) × B → B × (X → B) :=
    fun q => (q.1 x, Function.update q.1 x q.2)
  apply card_le_card_of_injOn swap
  · intro q hq
    exact mem_product.mpr ⟨h _ (mem_product.mp hq).1, mem_univ _⟩
  · rintro ⟨u,c⟩ _ ⟨v,d⟩ _ e
    have h₁ : u x = v x := congrArg Prod.fst e
    have h₂ : Function.update u x c = Function.update v x d := congrArg Prod.snd e
    apply Prod.ext
    · change u = v
      funext y
      by_cases hy : y = x
      · exact hy.symm ▸ h₁
      · simpa [hy] using congrFun h₂ y
    · simpa using congrFun h₂ x

private lemma transfer {X I J B D : Type}
    [Fintype X] [Fintype B] [Fintype I] [Fintype D]
    [DecidableEq X] [DecidableEq B] [DecidableEq D]
    (a : J → B) (p : I → J → X) (inj : ∀ i, Function.Injective (p i))
    (R : B → Finset D) (sep : Function.Injective R)
    (zero : ∃ b, R b = ∅) (closed : ∀ b c, ∃ d, R d = R b ∪ R c)
    (E : I → Finset (X × D))
    (edge : ∀ i x d, (x,d) ∈ E i ↔ ∃ j, p i j = x ∧ d ∈ R (a j))
    (W : Finset (X → B))
    (covers : ∀ w ∈ W, ∀ x, ∃ i, (∃ j, p i j = x) ∧ ∀ j, w (p i j) = a j)
    (x : X) (d : D) :
    let U := (univ : Finset I).powerset.image (fun T => T.biUnion E)
    W.card ≤ U.card ∧
    (U.filter (fun Y => (x,d) ∈ Y)).card * Fintype.card B ≤
      (univ.filter (fun b => d ∈ R b)).card * Fintype.card (X → B) := by
  classical
  intro U
  let pack (w : X → B) := univ.filter (fun z : X × D => z.2 ∈ R (w z.1))
  have mem (w : X → B) (y : X) (e : D) : (y,e) ∈ pack w ↔ e ∈ R (w y) := by
    simp [pack]
  constructor
  · apply card_le_card_of_injOn pack
    · intro w hw
      let T := univ.filter (fun i => ∀ j, w (p i j) = a j)
      refine mem_image.mpr ⟨T, mem_powerset.mpr (subset_univ _), ?_⟩
      ext ⟨y,e⟩
      rw [mem_biUnion, mem]
      constructor
      · rintro ⟨i,hi,hie⟩
        obtain ⟨j,rfl,hj⟩ := (edge i y e).mp hie
        rw [(mem_filter.mp hi).2 j]
        exact hj
      · intro he
        obtain ⟨i,⟨j,rfl⟩,hi⟩ := covers w hw y
        exact ⟨i, mem_filter.mpr ⟨mem_univ _,hi⟩,
          (edge _ _ _).mpr ⟨j,rfl,by rwa [← hi j]⟩⟩
    · intro u _ v _ h
      funext y
      apply sep
      ext e
      rw [← mem, ← mem, h]
  · have existsRow (T : Finset I) (y : X) :
        ∃ b, ∀ e, (y,e) ∈ T.biUnion E ↔ e ∈ R b := by
      induction T using Finset.induction_on with
      | empty =>
        obtain ⟨b,hb⟩ := zero
        exact ⟨b,by simp [hb]⟩
      | @insert i T _ ih =>
        obtain ⟨b,hb⟩ := ih
        rw [biUnion_insert]
        by_cases hit : ∃ j, p i j = y
        · obtain ⟨j,rfl⟩ := hit
          obtain ⟨c,hc⟩ := closed (a j) b
          refine ⟨c,fun e => ?_⟩
          rw [mem_union, edge, hb, hc, mem_union]
          simp only [(inj i).eq_iff, exists_eq_left]
        · refine ⟨b,fun e => ?_⟩
          rw [mem_union, edge, hb]
          exact or_iff_right (fun ⟨j,hj,_⟩ => hit ⟨j,hj⟩)
    let Y := univ.filter (fun w : X → B => d ∈ R (w x))
    have sub : U.filter (fun Z => (x,d) ∈ Z) ⊆ Y.image pack := by
      intro Z hZ
      obtain ⟨hz,hd⟩ := mem_filter.mp hZ
      obtain ⟨T,_,rfl⟩ := mem_image.mp hz
      choose w hw using existsRow T
      refine mem_image.mpr ⟨w,mem_filter.mpr ⟨mem_univ _, (hw x d).mp hd⟩,?_⟩
      ext ⟨y,e⟩
      exact (mem w y e).trans (hw y e).symm
    exact (Nat.mul_le_mul_right _ ((card_le_card sub).trans card_image_le)).trans
      (cylinder x _ Y (fun w hw => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hw).2⟩))

-- Lift site permutations to the product and control repeated incidences.
private lemma liftGraph (q : H2) {X I J B D : Type}
    [Fintype X] [Fintype I] [Fintype D] [DecidableEq X] [DecidableEq D]
    (a : J → B) (onto : Function.Surjective a)
    (R : B → Finset D) (used : ∀ d, ∃ b, d ∈ R b)
    (diff : ∀ d e, (∀ b, d ∈ R b ↔ e ∈ R b) → d = e)
    (p : I → J → X) (inj : ∀ i, Function.Injective (p i))
    (twice : ∀ x j, ∃ i l, i ≠ l ∧ p i j = x ∧ p l j = x)
    (meet : ∀ i l, i ≠ l → ∃ x, ∀ j t, p i j = p l t → p i j = x)
    (symm : ∀ i l, ∃ (σ : Equiv.Perm X) (τ : Equiv.Perm I),
      τ i = l ∧ ∀ r j, σ (p r j) = p (τ r) j)
    (E : I → Finset (X × D))
    (edge : ∀ i x d, (x,d) ∈ E i ↔ ∃ j, p i j = x ∧ d ∈ R (a j))
    {r b k : ℕ} (hr : 2 ≤ r) (hb : 1 ≤ b) (hk : 2 ≤ k)
    (rank : ∀ i, (E i).card = r) (dim : Fintype.card D ≤ Nat.log 2 r)
    (large : (q r b k hr hb hk).choose ≤ Fintype.card (X × D))
    (sparse : Fintype.card I ≤ b * Fintype.card (X × D) * Nat.log 2 (Fintype.card (X × D))) :
    let U := (univ : Finset I).powerset.image (fun T => T.biUnion E)
    ∃ z, (k - 1) * U.card ≤ 2 * k * (U.filter (fun Y => z ∈ Y)).card := by
  classical
  have common (i l : I) (hil : i ≠ l) :
      ∃ x, ∀ z : X × D, z ∈ E i → z ∈ E l → z.1 = x := by
    obtain ⟨x,hx⟩ := meet i l hil
    refine ⟨x,?_⟩
    rintro ⟨y,d⟩ hi hl
    obtain ⟨j,rfl,_⟩ := (edge _ _ _).mp hi
    obtain ⟨t,ht,_⟩ := (edge _ _ _).mp hl
    exact hx j t ht.symm
  have two (z : X × D) : ∃ i l, i ≠ l ∧ z ∈ E i ∧ z ∈ E l := by
    obtain ⟨x,d⟩ := z
    obtain ⟨c,hc⟩ := used d
    obtain ⟨j,rfl⟩ := onto c
    obtain ⟨i,l,h,hi,hl⟩ := twice x j
    exact ⟨i,l,h,(edge _ _ _).mpr ⟨j,hi,hc⟩,(edge _ _ _).mpr ⟨j,hl,hc⟩⟩
  let block (x : X) := (univ : Finset D).image (fun d => (x,d))
  have small (x) : (block x).card ≤ Nat.log 2 r :=
    card_image_le.trans (by rw [card_univ]; exact dim)
  have inside (x) (z : X × D) (e : z.1 = x) : z ∈ block x :=
    mem_image.mpr ⟨z.2,mem_univ _,by rw [← e]⟩
  refine (q r b k hr hb hk).choose_spec _ _ large sparse E rank ?_ ?_ ?_ ?_ ?_
  · intro z
    obtain ⟨i,_,_,hi,_⟩ := two z
    exact ⟨i,hi⟩
  · rintro ⟨x,d⟩ ⟨y,e⟩ same
    obtain ⟨i,l,h,hi,hl⟩ := two (x,d)
    obtain ⟨u,hu⟩ := common i l h
    have xy : x = y := (hu _ hi hl).trans (hu _ ((same i).mp hi) ((same l).mp hl)).symm
    subst y
    refine Prod.ext rfl (diff d e ?_)
    intro c
    obtain ⟨j,rfl⟩ := onto c
    obtain ⟨s,_,_,hs,_⟩ := twice x j
    have atSlot (f : D) : (x,f) ∈ E s ↔ f ∈ R (a j) := by
      rw [edge, ← hs]
      simp only [(inj s).eq_iff, exists_eq_left]
    exact (atSlot d).symm.trans ((same s).trans (atSlot e))
  · intro i l
    obtain ⟨σ,τ,hτ,hσ⟩ := symm i l
    refine ⟨σ.prodCongr (Equiv.refl D),τ,hτ,?_⟩
    rintro s ⟨x,d⟩
    change (x,d) ∈ E s ↔ (σ x,d) ∈ E (τ s)
    simp only [edge, ← hσ, σ.injective.eq_iff]
  · intro i l h
    obtain ⟨x,hx⟩ := common i l h
    exact ⟨block x,small x,fun z hi hl => inside x z (hx z hi hl)⟩
  · intro z
    refine ⟨block z.1,small _,?_⟩
    intro i l h hi hl y yi yl
    obtain ⟨x,hx⟩ := common i l h
    exact inside _ _ ((hx y yi yl).trans (hx z hi hl).symm)

-- Repeat the alphabet to make a whole site fit the logarithmic bound.
private lemma abundant (h : H1) (q : H2) {B D : Type}
    [Fintype B] [Fintype D] [DecidableEq D]
    (hn : 2 ≤ Fintype.card B) (hd : 0 < Fintype.card D)
    (R : B → Finset D) (sep : Function.Injective R)
    (zero : ∃ b, R b = ∅) (closed : ∀ b c, ∃ d, R d = R b ∪ R c)
    (used : ∀ d, ∃ b, d ∈ R b)
    (diff : ∀ d e, (∀ b, d ∈ R b ↔ e ∈ R b) → d = e) :
    ∃ d, Fintype.card B ≤ 2 * (univ.filter (fun b => d ∈ R b)).card := by
  classical
  let N := 2 ^ Fintype.card D
  have hN : 2 ≤ N := by
    simpa using Nat.pow_le_pow_right (show 0 < 2 by decide) hd
  let J := B × Fin N
  let a : J → B := Prod.fst
  have onto : Function.Surjective a := fun b => ⟨(b,⟨0,by omega⟩),rfl⟩
  let T := (univ : Finset (J × D)).filter (fun z => z.2 ∈ R (a z.1))
  obtain ⟨d₀⟩ := Fintype.card_pos_iff.mp hd
  obtain ⟨c,hc⟩ := used d₀
  have lower : N ≤ T.card := by
    rw [← Fintype.card_fin N, ← card_univ]
    apply card_le_card_of_injOn (fun i => ((c,i),d₀))
    · exact fun _ _ => mem_filter.mpr ⟨mem_univ _,hc⟩
    · exact fun _ _ _ _ e => congrArg (fun z : J × D => z.1.2) e
  have hr := hN.trans lower
  have dim := Nat.le_log_of_pow_le (show 1 < 2 by decide) lower
  let k := 2 * Fintype.card B
  have hk : 2 ≤ k := by unfold k; omega
  obtain ⟨b,hb,place⟩ := h J B hn a onto k hk
  obtain ⟨X,I,fX,fI,decX,p,large,sparse,inj,twice,meet,symm,W,hw,covers⟩ :=
    place (q T.card b k hr hb hk).choose
  have le : Fintype.card X ≤ Fintype.card (X × D) :=
    Fintype.card_le_of_injective (fun x => (x,d₀)) (fun _ _ e => congrArg Prod.fst e)
  let push (i : I) (z : J × D) := (p i z.1,z.2)
  let E (i : I) := T.image (push i)
  have edge (i : I) (x : X) (d : D) :
      (x,d) ∈ E i ↔ ∃ j, p i j = x ∧ d ∈ R (a j) := by
    constructor
    · intro he
      obtain ⟨⟨j,e⟩,hj,eq⟩ := mem_image.mp he
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (show (p i j,e) = (x,d) from eq)
      exact ⟨j,rfl,(mem_filter.mp hj).2⟩
    · rintro ⟨j,rfl,hj⟩
      exact mem_image.mpr ⟨(j,d),mem_filter.mpr ⟨mem_univ _,hj⟩,rfl⟩
  have rank (i : I) : (E i).card = T.card := by
    apply card_image_of_injOn
    intro z _ y _ he
    exact Prod.ext (inj i (congrArg Prod.fst he)) (congrArg (fun t : X × D => t.2) he)
  obtain ⟨⟨x,d⟩,hg⟩ := liftGraph q a onto R used diff p inj twice meet symm E edge
    hr hb hk rank dim (large.trans le)
    (sparse.trans (Nat.mul_le_mul (Nat.mul_le_mul_left b le) (Nat.log_mono_right le)))
  obtain ⟨hu,hf⟩ := transfer a p inj R sep zero closed E edge W covers x d
  exact ⟨d,numerical rfl hn (Fintype.card_pos_iff.mpr ⟨fun _ => c⟩) hw hu hg hf⟩

-- Use distinct nonempty columns as vertices, keeping the original rows
-- as the alphabet so that the frequency comparison loses no multiplicity.
theorem main : H1 → H2 → OMA.R_Constant6a_c6a_eq_half_R2.H2 := by
  classical
  intro h q A he hu _ _ _ _ _ _ _ _ _ _ _ _ _ size _
  let col (i : ℕ) := (univ : Finset ↥A).filter (fun b => i ∈ b.val)
  let D := (A.biUnion id).image col
  let R (b : ↥A) := (univ : Finset ↥D).filter (fun d => b ∈ d.val)
  have mem (b : ↥A) (d : ↥D) : d ∈ R b ↔ b ∈ d.val := by simp [R]
  have atCol (b : ↥A) (i : ℕ) (hi : i ∈ A.biUnion id) :
      (⟨col i,mem_image_of_mem _ hi⟩ : ↥D) ∈ R b ↔ i ∈ b.val := by
    rw [mem]
    simp [col]
  have sep : Function.Injective R := by
    intro b c eq
    apply Subtype.ext
    ext i
    by_cases hi : i ∈ A.biUnion id
    · rw [← atCol b i hi, ← atCol c i hi, eq]
    · exact iff_of_false (fun hb => hi (mem_biUnion.mpr ⟨_,b.property,hb⟩))
        (fun hc => hi (mem_biUnion.mpr ⟨_,c.property,hc⟩))
  have zero : R ⟨∅,he⟩ = ∅ := by
    ext d
    obtain ⟨s,hs⟩ := d
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hs
    rw [atCol _ i hi]
    simp
  have closed (b c : ↥A) : ∃ u, R u = R b ∪ R c := by
    refine ⟨⟨_,hu _ b.property _ c.property⟩,?_⟩
    ext d
    obtain ⟨s,hs⟩ := d
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hs
    rw [mem_union, atCol _ i hi, atCol _ i hi, atCol _ i hi]
    exact mem_union
  have used (d : ↥D) : ∃ b, d ∈ R b := by
    obtain ⟨s,hs⟩ := d
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hs
    obtain ⟨Y,hY,hy⟩ := mem_biUnion.mp hi
    exact ⟨⟨Y,hY⟩,(atCol _ i hi).mpr hy⟩
  have diff (d e : ↥D) (eq : ∀ b, d ∈ R b ↔ e ∈ R b) : d = e := by
    apply Subtype.ext
    ext b
    rw [← mem, ← mem, eq]
  have hn : 2 ≤ Fintype.card ↥A := by rw [Fintype.card_coe]; omega
  have hd : 0 < Fintype.card ↥D := by
    obtain ⟨Y,hY,hne⟩ := exists_mem_notMem_of_card_lt_card
      (show ({∅} : Finset (Finset ℕ)).card < A.card by rw [card_singleton]; omega)
    obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr (mt mem_singleton.mpr hne)
    exact Fintype.card_pos_iff.mpr ⟨⟨col i,mem_image_of_mem _ (mem_biUnion.mpr ⟨Y,hY,hi⟩)⟩⟩
  obtain ⟨d,hd⟩ := abundant h q hn hd R sep ⟨_,zero⟩ closed used diff
  obtain ⟨s,hs⟩ := d
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hs
  rw [Fintype.card_coe] at hd
  refine ⟨i,hd.trans (Nat.mul_le_mul_left _ ?_)⟩
  apply card_le_card_of_injOn (fun b : ↥A => b.val)
  · intro b hb
    exact mem_filter.mpr ⟨b.property,(atCol b i hi).mp (mem_filter.mp hb).2⟩
  · exact Subtype.val_injective.injOn

end OMA.R_Constant6a_c6a_eq_half_R2_H2_R1
