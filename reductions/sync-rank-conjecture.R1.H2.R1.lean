import OMAReductions.R_sync_rank_conjecture_R1

-- Reduction sync-rank-conjecture.R1.H2.R1 of step sync-rank-conjecture.R1.H2
-- Credit: @winsid96

/-!
# Reaching minimum rank via the stability quotient

The rank problem is in §2.1 of https://arxiv.org/abs/2511.09703.
For the stability relation see J. Kari, Synchronization and Stability
of Finite Automata, J.UCS 8 (2002), p. 272. Two states are stable
if after every word some continuation merges them.

The stability quotient preserves minimum rank r and has no distinct
stable pair. Once a prefix has rank r on this quotient, the only
pairs that can still merge are stable. If there are P such unordered
pairs in the entire automaton and the prefix has rank r+b, at most
b(2P+1-b)/2 further letters suffice.

For q stability classes let d = n-q and a = q-r. The quotient bound
lifts if 2P ≤ 3d (in particular for classes of size at most three)
or 2P+1 ≤ 3d+4a. When q=r a singular first letter saves one drop.
-/

namespace OMA.R_sync_rank_conjecture_R1_H2_R1
open OMA.S_sync_rank_conjecture Finset

/-- The quotient problem. Every distinct pair can be sent to a pair
that no continuation merges. -/
def H1 : Prop :=
  ∀ (q k : ℕ) (ζ : Aut q k) (m : List (Fin k)),
    (∀ v, rank ζ m ≤ rank ζ v) → 2 ≤ rank ζ m → rank ζ m < q →
    (∀ x y, x ≠ y → ∃ u, ∀ v, act ζ (u ++ v) x ≠ act ζ (u ++ v) y) →
    ∃ w, rank ζ w = rank ζ m ∧ w.length ≤ (q - rank ζ m)^2

/-- The remaining lifting problem. The stability quotient already
has a short word. There is a class of size at least four, the total
pair count is large, and no short prefix above minimum rank
that minimizes the quotient rank meets the completion estimate. -/
def H2 : Prop :=
  ∀ (n k : ℕ) (δ : Aut n k) (m : List (Fin k)),
    (∀ v, rank δ m ≤ rank δ v) → 2 ≤ rank δ m →
    ∀ (q : ℕ) (π : Fin n → Fin q), Function.Surjective π →
    (∀ x y, π x = π y ↔ ∀ u, ∃ v, act δ (u ++ v) x = act δ (u ++ v) y) →
    (∃ u, ((univ.image (act δ u)).image π).card = rank δ m ∧
      u.length ≤ (q - rank δ m)^2) →
    (∃ z, 4 ≤ (univ.filter fun x => π x = z).card) →
    ∀ P : ℕ, P = ∑ z, ((univ.filter fun x => π x = z).card).choose 2 →
    3*(n-q) < 2*P → 3*(n-q) + 4*(q - rank δ m) ≤ 2*P →
    (∀ u : List (Fin k), u.length ≤ max 1 ((q - rank δ m)^2) →
      rank δ m < rank δ u → ((univ.image (act δ u)).image π).card = rank δ m →
      let b := rank δ u - rank δ m
      2*(n - rank δ m)^2 + b^2 < 2*u.length + b*(2*P+1)) →
    ∃ w, rank δ w = rank δ m ∧ w.length ≤ (n - rank δ m)^2

variable {n k q : ℕ}

-- The shortest-drop argument here and below adapts the pair count
-- from #398846 by the same author, restricted to stability classes.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9510bd36313d7f169a6a05c03ea627abac95c7df/reductions/sync-rank-conjecture.R2.H2.R1.H1.R1.lean
private lemma image_append (δ : Aut n k) (u v : List (Fin k)) :
    univ.image (act δ (u ++ v)) = (univ.image (act δ u)).image (act δ v) := by
  rw [image_image]
  exact congrArg (fun f : Fin n → Fin n => univ.image f)
    (show act δ (u ++ v) = act δ v ∘ act δ u from funext fun _ => List.foldl_append)

private lemma collision (δ : Aut n k) (u v : List (Fin k))
    {x y : Fin n} (hx : x ∈ univ.image (act δ u)) (hy : y ∈ univ.image (act δ u))
    (hne : x ≠ y) (he : act δ v x = act δ v y) :
    rank δ (u ++ v) < rank δ u := by
  unfold rank
  rw [image_append]
  exact lt_of_le_of_ne card_image_le (fun h => hne (card_image_iff.mp h hx hy he))

private lemma short_drop (δ : Aut n k) (m u : List (Fin k)) (hu : rank δ m < rank δ u) :
    ∃ v, rank δ (u ++ v) < rank δ u ∧
      ∀ w, rank δ (u ++ w) < rank δ u → v.length ≤ w.length := by
  classical
  have ex : ∃ d, ∃ w : List (Fin k), w.length = d ∧ rank δ (u ++ w) < rank δ u := by
    refine ⟨_, m, rfl, lt_of_le_of_lt ?_ hu⟩
    unfold rank
    rw [image_append]
    exact card_le_card (image_mono (act δ m) (subset_univ _))
  obtain ⟨v, hv, hd⟩ := Nat.find_spec ex
  exact ⟨v, hd, fun w hw => hv.le.trans (Nat.find_min' ex ⟨w, rfl, hw⟩)⟩

/-- A minimum word collapses every stable pair. -/
lemma stable_merge (δ : Aut n k) (m : List (Fin k)) (hm : ∀ v, rank δ m ≤ rank δ v)
    (x y : Fin n) (h : ∀ u, ∃ v, act δ (u ++ v) x = act δ (u ++ v) y) :
    act δ m x = act δ m y := by
  by_contra hne
  obtain ⟨v, hv⟩ := h m
  unfold act at hv
  rw [List.foldl_append, List.foldl_append] at hv
  exact (hm _).not_gt (collision δ m v (mem_image_of_mem _ (mem_univ x))
    (mem_image_of_mem _ (mem_univ y)) hne hv)

lemma stable_quotient (δ : Aut n k) :
    ∃ (q : ℕ) (π : Fin n → Fin q), Function.Surjective π ∧
      ∀ x y, π x = π y ↔ ∀ u, ∃ v, act δ (u ++ v) x = act δ (u ++ v) y := by
  classical
  let s : Setoid (Fin n) := {
    r := fun x y => ∀ u, ∃ v, act δ (u ++ v) x = act δ (u ++ v) y
    iseqv := {
      refl := fun _ _ => ⟨[], rfl⟩
      symm := by
        intro x y h u
        obtain ⟨v,hv⟩ := h u
        exact ⟨v,hv.symm⟩
      trans := by
        intro x y z h g u
        obtain ⟨v, hv⟩ := h u
        obtain ⟨w, hw⟩ := g (u ++ v)
        refine ⟨v ++ w, ?_⟩
        rw [← List.append_assoc]
        refine Eq.trans ?_ hw
        exact (List.foldl_append).trans ((congrArg (act δ w) hv).trans List.foldl_append.symm)
    }
  }
  let _ := Fintype.ofFinite (Quotient s)
  let e := Fintype.equivFin (Quotient s)
  refine ⟨_, fun x => e (Quotient.mk s x), ?_, fun x y => ?_⟩
  · exact e.surjective.comp Quotient.mk_surjective
  rw [e.injective.eq_iff]
  exact ⟨Quotient.exact, @Quotient.sound _ s x y⟩

private lemma preserves (δ : Aut n k) (π : Fin n → Fin q)
    (st : ∀ x y, π x = π y ↔ ∀ u, ∃ v, act δ (u ++ v) x = act δ (u ++ v) y)
    {x y} (he : π x = π y) (w : List (Fin k)) : π (act δ w x) = π (act δ w y) := by
  apply (st _ _).mpr
  intro u
  obtain ⟨v,hv⟩ := (st _ _).mp he (w ++ u)
  refine ⟨v, ?_⟩
  rw [List.append_assoc] at hv
  simpa only [act, List.foldl_append] using hv

/-- The quotient has the same minimum rank. Its minimum word costs
at most the square of the quotient deficiency, assuming H1. -/
lemma quotient_word (h : H1) (δ : Aut n k) (m : List (Fin k))
    (hm : ∀ v, rank δ m ≤ rank δ v) (hr : 2 ≤ rank δ m)
    (π : Fin n → Fin q) (sur : Function.Surjective π)
    (st : ∀ x y, π x = π y ↔ ∀ u, ∃ v, act δ (u ++ v) x = act δ (u ++ v) y) :
    rank δ m ≤ q ∧
    (∃ u, ((univ.image (act δ u)).image π).card = rank δ m ∧ u.length ≤ (q - rank δ m)^2) ∧
    (∀ u, ((univ.image (act δ u)).image π).card = rank δ m →
      ∀ v, ((univ.image (act δ (u ++ v))).image π).card = rank δ m) ∧
    (∀ u, ((univ.image (act δ u)).image π).card = rank δ m →
      ∀ x ∈ univ.image (act δ u), ∀ y ∈ univ.image (act δ u),
      ∀ v, act δ v x = act δ v y → π x = π y) := by
  classical
  obtain ⟨f,hf⟩ := sur.hasRightInverse
  let ζ : Aut q k := fun i a => π (δ (f i) a)
  have run (w : List (Fin k)) (x : Fin n) : act ζ w (π x) = π (act δ w x) := by
    induction w generalizing x with
    | nil => rfl
    | cons a w ih =>
      change act ζ w (π (δ (f (π x)) a)) = π (act δ w (δ x a))
      rw [ih]
      exact preserves δ π st (hf (π x)) (a :: w)
  have img (u : List (Fin k)) :
      univ.image (act ζ u) = (univ.image (act δ u)).image π := by
    ext i
    constructor
    · intro hi
      obtain ⟨j, _, rfl⟩ := mem_image.mp hi
      obtain ⟨x, rfl⟩ := sur j
      exact mem_image.mpr ⟨_, mem_image_of_mem _ (mem_univ x), (run u x).symm⟩
    · intro hi
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hi
      obtain ⟨x, _, rfl⟩ := mem_image.mp hy
      exact mem_image.mpr ⟨_, mem_univ _, run u x⟩
  have lb (u) : rank δ m ≤ rank ζ u := by
    refine (hm (u ++ m)).trans ?_
    unfold rank
    rw [image_append, img]
    have sub : (univ.image (act δ u)).image (act δ m) ⊆
        ((univ.image (act δ u)).image π).image (fun i => act δ m (f i)) := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      exact mem_image.mpr ⟨_, mem_image_of_mem π hx,
        stable_merge δ m hm _ _ ((st _ _).mp (hf (π x)))⟩
    exact (card_le_card sub).trans card_image_le
  have eq : rank ζ m = rank δ m := by
    refine le_antisymm ?_ (lb m)
    unfold rank
    rw [img]
    exact card_image_le
  have sep (i j : Fin q) (hne : i ≠ j) :
      ∃ u, ∀ v, act ζ (u ++ v) i ≠ act ζ (u ++ v) j := by
    obtain ⟨x, rfl⟩ := sur i
    obtain ⟨y, rfl⟩ := sur j
    have notst := mt (st x y).mpr hne
    push Not at notst
    obtain ⟨u, hu⟩ := notst
    refine ⟨u, fun v hv => ?_⟩
    rw [run, run] at hv
    obtain ⟨w, hw⟩ := (st _ _).mp hv []
    apply hu (v ++ w)
    simpa only [List.nil_append, act, List.foldl_append] using hw
  have hq : rank δ m ≤ q := by
    rw [← eq]
    exact (card_le_univ _).trans_eq (Fintype.card_fin q)
  refine ⟨hq, ?_, ?_, ?_⟩
  · by_cases ht : rank δ m < q
    · obtain ⟨u, hu, hl⟩ := h q k ζ m (fun v => eq.le.trans (lb v))
        (by omega) (by omega) sep
      refine ⟨u, ?_, by rwa [eq] at hl⟩
      rw [← img]
      exact hu.trans eq
    · refine ⟨[], ?_, Nat.zero_le _⟩
      rw [← img]
      change (univ.image (id : Fin q → Fin q)).card = rank δ m
      rw [image_id, card_univ, Fintype.card_fin]
      omega
  · intro u hu v
    rw [← img] at hu ⊢
    refine le_antisymm ?_ (lb _)
    rw [image_append, ← hu]
    exact card_image_le
  · intro u hu x hx y hy v he
    rw [← img] at hu
    by_contra hn
    have heq : act ζ v (π x) = act ζ v (π y) := by rw [run, run, he]
    have hx' : π x ∈ univ.image (act ζ u) := by rw [img]; exact mem_image_of_mem _ hx
    have hy' : π y ∈ univ.image (act ζ u) := by rw [img]; exact mem_image_of_mem _ hy
    have hh := collision ζ u v hx' hy' hn heq
    change rank ζ u = _ at hu
    exact (lb _).not_gt (hh.trans_eq hu)

private lemma count_pairs (δ : Aut n k) (m u : List (Fin k))
    (hu : rank δ m < rank δ u) (E : Finset (Finset (Fin n)))
    (cover : ∀ x ∈ univ.image (act δ u), ∀ y ∈ univ.image (act δ u),
      ∀ t, act δ t x ≠ act δ t y → (∃ v, act δ v x = act δ v y) →
        {act δ t x, act δ t y} ∈ E) :
    ∃ v, rank δ (u ++ v) < rank δ u ∧
      v.length + (rank δ u - rank δ m) ≤ E.card + 1 := by
  classical
  obtain ⟨v, hd, hv⟩ := short_drop δ m u hu
  refine ⟨v, hd, ?_⟩
  let X := univ.image (act δ u)
  let B := E.filter (fun e => e ⊆ X)
  have hsub : B ⊆ E := filter_subset _ _
  have hX : X.card = rank δ u := rfl
  have hpair : (X.image (act δ v)).card < X.card := by
    unfold rank at hd
    rw [image_append] at hd
    exact hd
  obtain ⟨x, hx, y, hy, hne, he⟩ := exists_ne_map_eq_of_card_image_lt hpair
  have hinside : rank δ u ≤ rank δ m + B.card := by
    let pick (e : Finset (Fin n)) := if hn : e.Nonempty then hn.choose else x
    have hinj : Set.InjOn (act δ m) (↑(X \ B.image pick) : Set (Fin n)) := by
      intro p hp q hq hpq
      by_contra hn
      obtain ⟨hpX, hpB⟩ := mem_sdiff.mp hp
      obtain ⟨hqX, hqB⟩ := mem_sdiff.mp hq
      have hm : ({p,q} : Finset (Fin n)) ∈ B := by
        refine mem_filter.mpr ⟨cover p hpX q hqX [] hn ⟨m, hpq⟩, ?_⟩
        intro z hz
        rcases mem_insert.mp hz with hz | hz
        · exact hz.symm ▸ hpX
        · exact (mem_singleton.mp hz).symm ▸ hqX
      have hin : pick {p,q} ∈ ({p,q} : Finset (Fin n)) := by
        have hnon : ({p,q} : Finset (Fin n)).Nonempty := ⟨p, by simp⟩
        unfold pick
        rw [dif_pos hnon]
        exact hnon.choose_spec
      rcases mem_insert.mp hin with h1 | h2
      · exact hpB (mem_image.mpr ⟨_, hm, h1⟩)
      · exact hqB (mem_image.mpr ⟨_, hm, mem_singleton.mp h2⟩)
    have hrem : (X \ B.image pick).card ≤ rank δ m := by
      rw [← card_image_of_injOn hinj]
      exact card_le_card (image_mono (act δ m) (subset_univ _))
    have hcount : X.card ≤ (X \ B.image pick).card + (B.image pick).card :=
      card_le_card_sdiff_add_card
    have hpick : (B.image pick).card ≤ B.card := card_image_le
    omega
  let N := v.length - 1
  let pre (i : Fin N) := v.take (i.val+1)
  let a (i : Fin N) := act δ (pre i) x
  let b (i : Fin N) := act δ (pre i) y
  let edge (i : Fin N) : Finset (Fin n) := {a i, b i}
  have plen (i) : (pre i).length = i.val + 1 := by
    have hi : i.val < v.length - 1 := i.isLt
    exact List.length_take_of_le (by omega)
  have follows (i) : act δ (v.drop (i.val+1)) (a i) = act δ (v.drop (i.val+1)) (b i) := by
    have run (z) : act δ (v.drop (i.val+1)) (act δ (pre i) z) = act δ v z := by
      have hsplit : pre i ++ v.drop (i.val+1) = v := List.take_append_drop _ _
      calc
        _ = act δ (pre i ++ v.drop (i.val+1)) z := List.foldl_append.symm
        _ = act δ v z := by rw [hsplit]
    exact (run x).trans (he.trans (run y).symm)
  have bound (i) (w : List (Fin k)) (hw : act δ w (a i) = act δ w (b i)) :
      v.length ≤ i.val + 1 + w.length := by
    have hact (z) : act δ (pre i ++ w) z = act δ w (act δ (pre i) z) := List.foldl_append
    have hh := hv (pre i ++ w) (collision δ u _ hx hy hne
      ((hact x).trans (hw.trans (hact y).symm)))
    rwa [List.length_append, plen] at hh
  have maps : Set.MapsTo edge Set.univ (↑(E \ B) : Set (Finset (Fin n))) := by
    intro i _
    have hi : i.val < v.length - 1 := i.isLt
    have hab : a i ≠ b i := by
      intro heq
      have hh := bound i [] heq
      simp only [List.length_nil] at hh
      omega
    refine mem_sdiff.mpr ⟨cover x hx y hy (pre i) hab ⟨v, he⟩, fun hb => ?_⟩
    have heX := (mem_filter.mp hb).2
    have ax := heX (show a i ∈ edge i by simp [edge])
    have bx := heX (show b i ∈ edge i by simp [edge])
    have hh := hv _ (collision δ u _ ax bx hab (follows i))
    rw [List.length_drop] at hh
    omega
  have mono (i j) (hij : edge i = edge j) : j.val ≤ i.val := by
    let w := v.drop (j.val+1)
    have hsame (p) (hp : p ∈ edge i) : act δ w p = act δ w (b j) := by
      rw [hij] at hp
      rcases mem_insert.mp hp with h1 | h2
      · rw [h1]; exact follows j
      · rw [mem_singleton.mp h2]
    have hh := bound i w ((hsame _ (by simp [edge])).trans (hsame _ (by simp [edge])).symm)
    have hi : i.val < v.length - 1 := i.isLt
    unfold w at hh
    rw [List.length_drop] at hh
    omega
  have hcard : (univ : Finset (Fin N)).card ≤ (E \ B).card :=
    card_le_card_of_injOn edge (by simpa only [coe_univ] using maps)
      (fun i _ j _ h => Fin.ext (le_antisymm (mono j i h.symm) (mono i j h)))
  rw [card_univ, Fintype.card_fin, card_sdiff_of_subset hsub] at hcard
  have := card_le_card hsub
  unfold N at hcard
  omega

private lemma budget_step {P b c p z : ℕ} (hc : c < b)
    (hp : p + b ≤ P + 1) (hz : 2*z + c^2 ≤ c*(2*P+1)) :
    2*(p+z) + b^2 ≤ b*(2*P+1) := by
  let t := b - (c+1)
  have he : b = c+1+t := by unfold t; omega
  have hle : b+c ≤ 2*P+1 := by omega
  have h := Nat.mul_le_mul_left t hle
  rw [he] at hp h ⊢
  nlinarith

/-- Once the quotient rank is minimal, each of the b remaining
drops at excess j costs at most P+1-j. Skipped drops cost nothing. -/
lemma completion (δ : Aut n k) (m : List (Fin k))
    (hm : ∀ v, rank δ m ≤ rank δ v) (π : Fin n → Fin q)
    (st : ∀ x y, π x = π y ↔ ∀ u, ∃ v, act δ (u ++ v) x = act δ (u ++ v) y)
    (keep : ∀ u, ((univ.image (act δ u)).image π).card = rank δ m →
      ∀ v, ((univ.image (act δ (u ++ v))).image π).card = rank δ m)
    (same : ∀ u, ((univ.image (act δ u)).image π).card = rank δ m →
      ∀ x ∈ univ.image (act δ u), ∀ y ∈ univ.image (act δ u),
      ∀ v, act δ v x = act δ v y → π x = π y)
    (P : ℕ) (hP : P = ∑ z, ((univ.filter fun x => π x = z).card).choose 2)
    (b : ℕ) (u : List (Fin k)) (hu : rank δ u = rank δ m + b)
    (hp : ((univ.image (act δ u)).image π).card = rank δ m) :
    ∃ w, rank δ (u ++ w) = rank δ m ∧ 2*w.length + b^2 ≤ b*(2*P+1) := by
  let F (z) := (univ.filter fun x => π x = z).powersetCard 2
  let E := univ.biUnion F
  have size : E.card ≤ P := by
    rw [hP]
    have hc : E.card ≤ ∑ z, (F z).card := card_biUnion_le
    simpa only [F, card_powersetCard] using hc
  induction b using Nat.strong_induction_on generalizing u with
  | h b ih =>
    by_cases hz : b = 0
    · subst b
      exact ⟨[], by simpa using hu, by simp⟩
    have cover : ∀ x ∈ univ.image (act δ u), ∀ y ∈ univ.image (act δ u),
        ∀ t, act δ t x ≠ act δ t y → (∃ v, act δ v x = act δ v y) →
          {act δ t x, act δ t y} ∈ E := by
      rintro x hx y hy t hne ⟨v, hv⟩
      have he := preserves δ π st (same u hp x hx y hy v hv) t
      refine mem_biUnion.mpr ⟨π (act δ t y), mem_univ _,
        mem_powersetCard.mpr ⟨?_, card_pair hne⟩⟩
      intro p hmem
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rcases mem_insert.mp hmem with heq | heq
      · rwa [heq]
      · rw [mem_singleton.mp heq]
    obtain ⟨v, hd, hcost⟩ := count_pairs δ m u (by omega) E cover
    let c := rank δ (u ++ v) - rank δ m
    have hc : c < b := by unfold c; omega
    have he : rank δ (u ++ v) = rank δ m + c := by
      unfold c
      have := hm (u ++ v)
      omega
    obtain ⟨z, hr, hlen⟩ := ih c hc (u ++ v) he (keep u hp v)
    refine ⟨v ++ z, by rwa [← List.append_assoc], ?_⟩
    rw [List.length_append]
    exact budget_step hc (by omega) hlen

private lemma excess (π : Fin n → Fin q) (sur : Function.Surjective π)
    (X : Finset (Fin n)) : X.card - (X.image π).card ≤ n - q := by
  have sub : univ \ X.image π ⊆ (univ \ X).image π := by
    intro z hz
    obtain ⟨x, rfl⟩ := sur z
    exact mem_image.mpr ⟨x, mem_sdiff.mpr ⟨mem_univ _,
      fun h => (mem_sdiff.mp hz).2 (mem_image_of_mem π h)⟩, rfl⟩
  have h := (card_le_card sub).trans card_image_le
  rw [card_sdiff_of_subset (subset_univ _), card_sdiff_of_subset (subset_univ _),
    card_univ, card_univ, Fintype.card_fin, Fintype.card_fin] at h
  have hx := card_le_univ X
  rw [Fintype.card_fin] at hx
  omega

private lemma small_classes (π : Fin n → Fin q) (sur : Function.Surjective π)
    (small : ∀ z, (univ.filter fun x => π x = z).card ≤ 3) :
    2*(∑ z, ((univ.filter fun x => π x = z).card).choose 2) ≤ 3*(n-q) := by
  let F (z) := univ.filter fun x => π x = z
  have hsum : ∑ z, (F z).card = n := by
    have h := card_eq_sum_card_image π univ
    rw [image_univ_of_surjective sur, card_univ, Fintype.card_fin] at h
    exact h.symm
  have hs (z) (_hz : z ∈ (univ : Finset (Fin q))) :
      2*(F z).card.choose 2 + 3 ≤ 3*(F z).card := by
    have hu : (F z).card ≤ 3 := small z
    obtain ⟨x,h⟩ := sur z
    have hl : 0 < (F z).card := card_pos.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, h⟩⟩
    have : (F z).card = 1 ∨ (F z).card = 2 ∨ (F z).card = 3 := by omega
    rcases this with h1 | h2 | h3
    · rw [h1]; decide
    · rw [h2]; decide
    · rw [h3]; decide
  have hsize := sum_le_sum hs
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, hsum, sum_const, Nat.nsmul_eq_mul,
    card_univ, Fintype.card_fin] at hsize
  unfold F at hsize
  omega

private lemma dense {P b d a l : ℕ} (hb : b ≤ d) (hl : l ≤ a^2)
    (fail : 2*(d+a)^2 + b^2 < 2*l + b*(2*P+1)) :
    3*d + 4*a ≤ 2*P := by
  by_contra! he
  have hx := Nat.mul_le_mul_left b (show 2*P+1 ≤ 3*d+4*a by omega)
  let t := d - b
  have hd : d = b+t := by unfold t; omega
  rw [hd] at hx fail
  nlinarith

private lemma dense_full {P b d : ℕ} (hb : b < d)
    (fail : 2*d^2 + b^2 < 2 + b*(2*P+1)) : 3*d < 2*P := by
  by_contra! he
  have hx := Nat.mul_le_mul_left b he
  let t := d - (b+1)
  have hd : d = b+1+t := by unfold t; omega
  rw [hd] at hx fail
  nlinarith

private lemma finish (h₁ : H1) (h₂ : H2) (δ : Aut n k)
    (sing : ∃ a : Fin k, ¬ Function.Injective (fun x : Fin n => δ x a))
    (m : List (Fin k)) (hm : ∀ v, rank δ m ≤ rank δ v) (hr : 2 ≤ rank δ m) :
    ∃ w, rank δ w = rank δ m ∧ w.length ≤ (n - rank δ m)^2 := by
  classical
  obtain ⟨q, π, sur, st⟩ := stable_quotient δ
  obtain ⟨hq, short, keep, same⟩ := quotient_word h₁ δ m hm hr π sur st
  have hn : q ≤ n := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_surjective π sur
  let P := ∑ z, ((univ.filter fun x => π x = z).card).choose 2
  by_contra bad
  have fails (u) (hp : ((univ.image (act δ u)).image π).card = rank δ m) :
      let b := rank δ u - rank δ m
      2*(n - rank δ m)^2 + b^2 < 2*u.length + b*(2*P+1) := by
    let b := rank δ u - rank δ m
    have he : rank δ u = rank δ m + b := by unfold b; have := hm u; omega
    obtain ⟨w, hw, hl⟩ := completion δ m hm π st keep same P rfl b u he hp
    have ht : (n - rank δ m)^2 < u.length + w.length := by
      apply lt_of_not_ge
      exact fun h => bad ⟨u ++ w, hw, by rwa [List.length_append]⟩
    change 2*(n - rank δ m)^2 + b^2 < 2*u.length + b*(2*P+1)
    omega
  obtain ⟨u, hp, hl⟩ := short
  have large : 3*(n-q) + 4*(q - rank δ m) ≤ 2*P := by
    have hb := excess π sur (univ.image (act δ u))
    rw [hp] at hb
    have hf := fails u hp
    rw [show n - rank δ m = n-q + (q - rank δ m) by omega] at hf
    exact dense hb hl hf
  have strict : 3*(n-q) < 2*P := by
    by_cases ht : rank δ m < q
    · omega
    have eq : q = rank δ m := by omega
    obtain ⟨a, ha⟩ := sing
    have drop : rank δ [a] < n := by
      unfold rank
      have hle : (univ.image (act δ [a])).card ≤ (univ : Finset (Fin n)).card := card_image_le
      have hne : (univ.image (act δ [a])).card ≠ (univ : Finset (Fin n)).card := by
        intro h
        apply ha
        exact fun x y hxy => card_image_iff.mp h (mem_univ x) (mem_univ y) hxy
      simpa only [card_univ, Fintype.card_fin] using lt_of_le_of_ne hle hne
    have hu : u = [] := List.length_eq_zero_iff.mp (by rw [eq] at hl; simpa using hl)
    subst u
    have hf := fails [a] (keep [] hp [a])
    rw [eq]
    exact dense_full (b := rank δ [a] - rank δ m) (by have := hm [a]; omega) hf
  have big : ∃ z, 4 ≤ (univ.filter fun x => π x = z).card := by
    by_contra! no
    exact strict.not_ge (small_classes π sur (fun z => Nat.le_of_lt_succ (no z)))
  exact bad (h₂ n k δ m hm hr q π sur st ⟨u, hp, hl⟩ big P rfl strict large
    (fun v _ _ hv => fails v hv))

theorem main : H1 → H2 → OMA.R_sync_rank_conjecture_R1.H2 := by
  classical
  intro h₁ h₂ n k δ _ sing lower
  have ex : ∃ r, ∃ w, rank δ w = r := ⟨_, [], rfl⟩
  obtain ⟨m, h⟩ := Nat.find_spec ex
  have hm (w) : rank δ m ≤ rank δ w := h.trans_le (Nat.find_min' ex ⟨w, rfl⟩)
  obtain ⟨w, hw, hl⟩ := finish h₁ h₂ δ sing m hm (lower m)
  exact ⟨w, fun v => hw.trans_le (hm v), by rwa [hw]⟩

end OMA.R_sync_rank_conjecture_R1_H2_R1
