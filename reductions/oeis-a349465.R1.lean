import OMAStatements.S_oeis_a349465
import Mathlib

/-!
# A sweep in the parameter for Ulam rigidity

Source: https://oeis.org/A349465. Related endpoint arguments appear in
A349463.R1 and #345272. Here we sample n only at 4 and changes of weak
order among affine functions. The number of parameter samples for a
fixed prefix is bounded independently of all coefficients.
-/

namespace OMA.R_oeis_a349465_R1

open OMA.S_oeis_a349465 Finset

private def ev (n : ℕ) (p : ℤ × ℤ) : ℤ := p.1 * n + p.2

private def hit (B : Finset ((ℤ × ℤ) × (ℤ × ℤ))) (n : ℕ) (x : ℤ) : Prop :=
  ∃ b ∈ B, ev n b.1 ≤ x ∧ x ≤ ev n b.2

private def way (B : Finset ((ℤ × ℤ) × (ℤ × ℤ))) (n : ℕ) (m x : ℤ) : Prop :=
  1 ≤ x ∧ x < m-x ∧ hit B n x ∧ hit B n (m-x)

private def rule (B : Finset ((ℤ × ℤ) × (ℤ × ℤ))) (n : ℕ) (m : ℤ) : Prop :=
  hit B n m ↔ if m ≤ n then m = 1 ∨ m = n else ∃! x, way B n m x

private def shifts (A : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  A ∪ A.image (fun p => (p.1, p.2+1)) ∪ A.image (fun p => (p.1, p.2-1))

private def events (D : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  let F := (D ×ˢ D).image (fun u => u.1 + u.2)
  F ∪ F.image (fun p => (p.1, p.2+1))

private def anchors (B : Finset ((ℤ × ℤ) × (ℤ × ℤ))) : Finset (ℤ × ℤ) :=
  {(0,0), (0,1), (1,0)} ∪ B.image Prod.fst ∪ B.image Prod.snd

private def agrees (D : Finset (ℤ × ℤ)) (n r : ℕ) (m s : ℤ) : Prop :=
  ∀ p ∈ D, ∀ q ∈ D,
    (ev n p ≤ ev n q ↔ ev r p ≤ ev r q) ∧
    (ev n p + ev n q ≤ m ↔ ev r p + ev r q ≤ s) ∧
    (m ≤ ev n p + ev n q ↔ s ≤ ev r p + ev r q)

/-- The first integer step across the weak inequality, with the tie
on the correct side. Parallel pairs can only add redundant tests. -/
private def crossing (p q : ℤ × ℤ) : ℕ :=
  if q.1 < p.1 then ((q.2-p.2) / (p.1-q.1) + 1).toNat
  else ((p.2-q.2-1) / (q.1-p.1) + 1).toNat

private def samples (E : Finset (ℤ × ℤ)) : Finset ℕ :=
  insert 4 ((E ×ˢ E).image (fun u => crossing u.1 u.2))

private def probes (D : Finset (ℤ × ℤ)) (n : ℕ) (m : ℤ) : Finset ℤ :=
  D.image (ev n) ∪ D.image (fun p => m - ev n p)

private def goodProbes (B : Finset ((ℤ × ℤ) × (ℤ × ℤ))) (n : ℕ) (m : ℤ) : Finset ℤ :=
  (probes (shifts (anchors B)) n m).filter (fun x =>
    1 ≤ x ∧ x < m-x ∧ (∃ b ∈ B, ev n b.1 ≤ x ∧ x ≤ ev n b.2) ∧
      (∃ b ∈ B, ev n b.1 ≤ m-x ∧ m-x ≤ ev n b.2))

private def test (B : Finset ((ℤ × ℤ) × (ℤ × ℤ))) (n : ℕ) (m : ℤ) : Prop :=
  hit B n m ↔ if m ≤ n then m = 1 ∨ m = n else (goodProbes B n m).card = 1

/-- A local transfer theorem for arbitrary lists of affine intervals. -/
def H1 : Prop := ∀ (B : Finset ((ℤ × ℤ) × (ℤ × ℤ))) (n r : ℕ) (m s : ℤ),
  agrees (shifts (anchors B)) n r m s → (rule B n m ↔ rule B r s)

/-- Check one-dimensional events at the initial parameter and at crossings. -/
def H2 : Prop :=
  ∀ (S : Set (ℤ × ℤ)) (a b c d : ℕ → ℤ), IsUX S → IsStd S a b c d →
  ∀ k : ℕ,
    let B := (range (k+1)).image (fun i => ((a i,b i),(c i,d i)))
    let E := events (shifts (anchors B))
    ∀ n ∈ samples E, 3 < n →
    ∀ p ∈ E, 1 ≤ ev n p → ev n p ≤ ev n (c k,d k) + 1 → test B n (ev n p)

variable {B : Finset ((ℤ × ℤ) × (ℤ × ℤ))} {n r : ℕ} {m s : ℤ}
  {A D : Finset (ℤ × ℤ)} {p : ℤ × ℤ}

private lemma sh (h : p ∈ A) : p ∈ shifts A :=
  mem_union_left _ (mem_union_left _ h)

private lemma zmem : (0,0) ∈ shifts (anchors B) := sh (by simp [anchors])
private lemma omem : (0,1) ∈ shifts (anchors B) := sh (by simp [anchors])
private lemma nmem : (1,0) ∈ shifts (anchors B) := sh (by simp [anchors])

private lemma ends {b : (ℤ × ℤ) × (ℤ × ℤ)} (h : b ∈ B) :
    b.1 ∈ anchors B ∧ b.2 ∈ anchors B :=
  ⟨mem_union_left _ (mem_union_right _ (mem_image_of_mem _ h)),
    mem_union_right _ (mem_image_of_mem _ h)⟩

private def twin (D : Finset (ℤ × ℤ)) (n r : ℕ) (m s x y : ℤ) : Prop :=
  ∃ p ∈ D, (x = ev n p ∧ y = ev r p) ∨ (x = m-ev n p ∧ y = s-ev r p)

private lemma flipA (h : agrees D n r m s) : agrees D r n s m :=
  fun p hp q hq => ⟨(h p hp q hq).1.symm, (h p hp q hq).2.1.symm, (h p hp q hq).2.2.symm⟩

private lemma flipT {x y : ℤ} (h : twin D n r m s x y) : twin D r n s m y x := by
  obtain ⟨p,hp,e⟩ := h
  exact ⟨p,hp,e.imp And.symm And.symm⟩

private lemma comp {x y u v : ℤ} (h : agrees D n r m s)
    (a : twin D n r m s x y) (b : twin D n r m s u v) : x ≤ u ↔ y ≤ v := by
  obtain ⟨p,hp,ha⟩ := a
  obtain ⟨q,hq,hb⟩ := b
  have e := h p hp q hq
  have f := h q hq p hp
  rcases ha with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    rcases hb with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> omega

private lemma direct (h : p ∈ D) : twin D n r m s (ev n p) (ev r p) :=
  ⟨p,h,Or.inl ⟨rfl,rfl⟩⟩

private lemma reflT {x y : ℤ} (h : twin D n r m s x y) :
    twin D n r m s (m-x) (s-y) := by
  obtain ⟨p,hp,ha⟩ := h
  refine ⟨p,hp,?_⟩
  rcases ha with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact Or.inr ⟨rfl,rfl⟩
  · exact Or.inl ⟨by omega, by omega⟩

private lemma shiftT {x y : ℤ} (h : twin A n r m s x y) :
    twin (shifts A) n r m s (x+1) (y+1) := by
  obtain ⟨p,hp,ha⟩ := h
  rcases ha with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨_,mem_union_left _ (mem_union_right _ (mem_image_of_mem _ hp)),
      Or.inl ⟨by simp [ev, add_assoc],by simp [ev, add_assoc]⟩⟩
  · exact ⟨_,mem_union_right _ (mem_image_of_mem _ hp),
      Or.inr ⟨by simp [ev]; omega,by simp [ev]; omega⟩⟩

private lemma keep {x y : ℤ} (h : agrees (shifts (anchors B)) n r m s)
    (a : twin (shifts (anchors B)) n r m s x y) (hx : hit B n x) : hit B r y := by
  obtain ⟨b,hb,hl,hu⟩ := hx
  exact ⟨b,hb,(comp h (direct (sh (ends hb).1)) a).mp hl,
    (comp h a (direct (sh (ends hb).2))).mp hu⟩

private lemma moveWay {x y : ℤ} (h : agrees (shifts (anchors B)) n r m s)
    (a : twin (shifts (anchors B)) n r m s x y) (hx : way B n m x) : way B r s y := by
  have hh := comp h (direct omem) a
  simp [ev] at hh
  exact ⟨hh.mp hx.1, lt_of_not_ge (fun e =>
    (not_le.mpr hx.2.1) ((comp h (reflT a) a).mpr e)), keep h a hx.2.2.1,
    keep h (reflT a) hx.2.2.2⟩

/-- Within a fixed pair of intervals every representation belongs to a
run starting at 1, a lower endpoint, or m minus an upper endpoint. -/
private lemma lower (r : ℕ) (s : ℤ) {x : ℤ} (hx : way B n m x) :
    ∃ u v, twin (anchors B) n r m s u v ∧ way B n m u ∧ u ≤ x ∧
      (u < x → way B n m (u+1)) := by
  obtain ⟨h1,h2,⟨b,hb,bl,bu⟩,⟨c,hc,cl,cu⟩⟩ := hx
  let u := max 1 (max (ev n b.1) (m-ev n c.2))
  have ht : ∃ v, twin (anchors B) n r m s u v := by
    rcases max_choice 1 (max (ev n b.1) (m-ev n c.2)) with h | h
    · refine ⟨_,⟨(0,1),by simp [anchors],Or.inl ⟨?_,rfl⟩⟩⟩
      simpa [u,ev] using h
    · rcases max_choice (ev n b.1) (m-ev n c.2) with j | j
      · exact ⟨_,⟨_,(ends hb).1,Or.inl ⟨h.trans j,rfl⟩⟩⟩
      · exact ⟨_,⟨_,(ends hc).2,Or.inr ⟨h.trans j,rfl⟩⟩⟩
  obtain ⟨v,hv⟩ := ht
  have hux : u ≤ x := by unfold u; omega
  have line : ∀ z : ℤ, u ≤ z → z ≤ x → way B n m z := by
    intro z hz hl
    unfold u at hz
    exact ⟨by omega,by omega,⟨b,hb,by omega,by omega⟩,⟨c,hc,by omega,by omega⟩⟩
  exact ⟨u,v,hv,line u le_rfl hux,hux,fun h => line _ (by omega) (by omega)⟩

private lemma wide {x y : ℤ} (h : twin A n r m s x y) :
    twin (shifts A) n r m s x y := by
  obtain ⟨p,hp,e⟩ := h
  exact ⟨p,sh hp,e⟩

private lemma moveUnique (h : agrees (shifts (anchors B)) n r m s)
    (w : ∃! x, way B n m x) : ∃! y, way B r s y := by
  obtain ⟨x,hx,ux⟩ := w
  obtain ⟨u,v,ht,hu,_,_⟩ := lower r s hx
  have hv := moveWay h (wide ht) hu
  refine ⟨v,hv,?_⟩
  intro y hy
  obtain ⟨z,t,ht',hz,hle,hsucc⟩ := lower n m hy
  have htway := moveWay (flipA h) (wide ht') hz
  have he := (ux t htway).trans (ux u hu).symm
  have hzy : z = y := by
    by_contra hne
    have ht1 := moveWay (flipA h) (shiftT ht') (hsucc (lt_of_le_of_ne hle hne))
    have e := ux _ ht1
    have e' := ux _ htway
    omega
  rw [← hzy]
  exact le_antisymm ((comp h (wide (flipT ht')) (wide ht)).mp he.le)
    ((comp h (wide ht) (wide (flipT ht'))).mp he.ge)

private lemma compareM (h : agrees (shifts (anchors B)) n r m s)
    (hp : p ∈ shifts (anchors B)) :
    (ev n p ≤ m ↔ ev r p ≤ s) ∧ (m ≤ ev n p ↔ s ≤ ev r p) := by
  simpa [ev] using (h p hp (0,0) zmem).2

theorem H1_holds : H1 := by
  intro B n r m s h
  have hn := compareM h nmem
  have ho := compareM h omem
  simp [ev] at hn ho
  have hm : twin (shifts (anchors B)) n r m s m s :=
    ⟨(0,0),zmem,Or.inr ⟨by simp [ev],by simp [ev]⟩⟩
  have hhit : hit B n m ↔ hit B r s := ⟨keep h hm,keep (flipA h) (flipT hm)⟩
  unfold rule
  rw [hhit]
  by_cases hle : s ≤ r
  · rw [if_pos (hn.2.mpr hle), if_pos hle]
    have e : (m = 1 ∨ m = ↑n) ↔ (s = 1 ∨ s = ↑r) := by omega
    rw [e]
  · rw [if_neg (mt hn.2.mp hle), if_neg hle, show (∃! x, way B n m x) ↔ (∃! y, way B r s y)
      from ⟨moveUnique h, moveUnique (flipA h)⟩]

private lemma probed {x y : ℤ} (h : twin D n r m s x y) : x ∈ probes D n m := by
  obtain ⟨p,hp,he⟩ := h
  rcases he with ⟨rfl,_⟩ | ⟨rfl,_⟩
  · exact mem_union_left _ (mem_image_of_mem _ hp)
  · exact mem_union_right _ (mem_image_of_mem _ hp)

private lemma mem_good {x : ℤ} :
    x ∈ goodProbes B n m ↔ x ∈ probes (shifts (anchors B)) n m ∧ way B n m x :=
  mem_filter

/-- Counting probes suffices even if the evaluated intervals overlap.
This avoids iterating over integers in any interval. -/
private lemma countProbes : (goodProbes B n m).card = 1 ↔ ∃! x, way B n m x := by
  rw [card_eq_one]
  constructor
  · rintro ⟨a,ha⟩
    have eq : ∀ x ∈ goodProbes B n m, x = a := by simp [ha]
    have wa := (mem_good.mp (show a ∈ goodProbes B n m by simp [ha])).2
    refine ⟨a,wa,?_⟩
    intro x hx
    obtain ⟨u,v,ht,hu,hl,hs⟩ := lower n m hx
    have e := eq u (mem_good.mpr ⟨probed (wide ht),hu⟩)
    by_contra ne
    have e' := eq (u+1) (mem_good.mpr ⟨probed (shiftT ht),hs (by omega)⟩)
    omega
  · rintro ⟨x,hx,ux⟩
    obtain ⟨u,v,ht,hu,_,_⟩ := lower n m hx
    have mem : u ∈ goodProbes B n m := mem_good.mpr ⟨probed (wide ht),hu⟩
    refine ⟨u,?_⟩
    ext a
    rw [mem_singleton]
    exact ⟨fun h => (ux a (mem_good.mp h).2).trans (ux u hu).symm, fun e => e.symm ▸ mem⟩

private lemma test_iff : test B n m ↔ rule B n m := by
  unfold test rule
  rw [countProbes]

theorem probe_bound (B : Finset ((ℤ × ℤ) × (ℤ × ℤ))) (n : ℕ) (m : ℤ) :
    (goodProbes B n m).card ≤ 2 * (shifts (anchors B)).card := by
  rw [two_mul]
  exact (card_filter_le _ _).trans ((card_union_le _ _).trans
    (Nat.add_le_add card_image_le card_image_le))

theorem event_bound (D : Finset (ℤ × ℤ)) : (events D).card ≤ 2 * D.card ^ 2 := by
  let F := (D ×ˢ D).image (fun u => u.1 + u.2)
  have h : F.card ≤ D.card ^ 2 := card_image_le.trans (by rw [card_product,sq])
  rw [two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add h (card_image_le.trans h))

private lemma sumEvent {q : ℤ × ℤ} (hp : p ∈ D) (hq : q ∈ D) :
    p + q ∈ events D :=
  mem_union_left _ (mem_image.mpr ⟨(p,q),mem_product.mpr ⟨hp,hq⟩,rfl⟩)

private lemma nextEvent {q : ℤ × ℤ} (hp : p ∈ D) (hq : q ∈ D) :
    ((p+q).1,(p+q).2+1) ∈ events D :=
  mem_union_right _ (mem_image_of_mem _ (mem_image.mpr ⟨(p,q),mem_product.mpr ⟨hp,hq⟩,rfl⟩))

private lemma evalAdd (n : ℕ) (p q : ℤ × ℤ) : ev n (p+q) = ev n p + ev n q := by
  simp only [ev,Prod.fst_add,Prod.snd_add]
  ring

/-- Select the last event at or below m, breaking ties arbitrarily. -/
private lemma sample (hm : 1 ≤ m) (hz : (0,0) ∈ D) (ho : (0,1) ∈ D)
    (ord : ∀ p ∈ events D, ∀ q ∈ events D,
      ev n p ≤ ev n q ↔ ev r p ≤ ev r q) :
    ∃ t ∈ events D, agrees D n r m (ev r t) := by
  let F := (events D).filter (fun p => ev n p ≤ m)
  have ne : F.Nonempty :=
    ⟨_,mem_filter.mpr ⟨sumEvent ho hz, by simpa [ev] using hm⟩⟩
  obtain ⟨t,ht,hmax⟩ := F.exists_max_image (ev n) ne
  obtain ⟨hte,htm⟩ := mem_filter.mp ht
  have cmp : ∀ p ∈ events D, ev n p ≤ m ↔ ev r p ≤ ev r t := by
    intro p hp
    rw [← ord p hp t hte]
    exact ⟨fun h => hmax p (mem_filter.mpr ⟨hp,h⟩),fun h => h.trans htm⟩
  refine ⟨t,hte,?_⟩
  intro p hp q hq
  have h0 := ord _ (sumEvent hp hz) _ (sumEvent hq hz)
  have h1 := cmp _ (sumEvent hp hq)
  have h2 := cmp _ (nextEvent hp hq)
  rw [evalAdd,evalAdd,evalAdd,evalAdd] at h0
  rw [evalAdd,evalAdd] at h1
  have aux : ∀ i : ℕ, ev i ((p+q).1,(p+q).2+1) = ev i p + ev i q + 1 := by
    intro i
    rw [← evalAdd]
    simp [ev,add_assoc]
  rw [aux,aux] at h2
  exact ⟨by omega,h1,by omega⟩


/-- No coefficient-size term enters this bound. -/
theorem sample_bound (E : Finset (ℤ × ℤ)) : (samples E).card ≤ E.card ^ 2 + 1 := by
  unfold samples
  refine (card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
  exact card_image_le.trans (by rw [card_product, sq])

private lemma quotientStep {a b : ℤ} (ha : 0 < a)
    (lo : ((n : ℤ)-1)*a ≤ b) (hi : b < (n : ℤ)*a) :
    (b / a + 1).toNat = n := by
  have h := (Int.le_ediv_iff_mul_le ha).mpr lo
  have h' := (Int.ediv_lt_iff_lt_mul ha).mpr hi
  omega

private lemma orderChange {q : ℤ × ℤ} (hn : 3 < n)
    (e : ¬ (ev n p ≤ ev n q ↔ ev (n-1) p ≤ ev (n-1) q)) : crossing p q = n := by
  unfold ev at e
  rw [Int.ofNat_sub (by omega : 1 ≤ n), Nat.cast_one] at e
  unfold crossing
  by_cases h : p.1 * ↑n + p.2 ≤ q.1 * ↑n + q.2
  · have h' : q.1 * (↑n-1) + q.2 < p.1 * (↑n-1) + p.2 := by omega
    have ha : p.1 < q.1 := by linarith
    rw [if_neg (not_lt.mpr ha.le)]
    exact quotientStep (by omega) (by linarith) (by linarith)
  · have h' : p.1 * (↑n-1) + p.2 ≤ q.1 * (↑n-1) + q.2 := by omega
    have ha : q.1 < p.1 := by linarith
    rw [if_pos ha]
    exact quotientStep (by omega) (by linarith) (by linarith)

private lemma sweep (h1 : H1) (z : ℤ × ℤ) (hz : z ∈ anchors B)
    (tests : ∀ n ∈ samples (events (shifts (anchors B))), 3 < n →
      ∀ p ∈ events (shifts (anchors B)), 1 ≤ ev n p → ev n p ≤ ev n z + 1 → rule B n (ev n p))
    (hn : 3 < n) (hm : 1 ≤ m) (hk : m ≤ ev n z + 1) : rule B n m := by
  induction n using Nat.strong_induction_on generalizing m with
  | h n ih =>
    let E := events (shifts (anchors B))
    have step : ∀ r : ℕ, (∀ p ∈ E, ∀ q ∈ E, ev n p ≤ ev n q ↔ ev r p ≤ ev r q) →
        (∀ t ∈ E, 1 ≤ ev r t → ev r t ≤ ev r z + 1 → rule B r (ev r t)) → rule B n m := by
      intro r ord good
      obtain ⟨t,ht,agr⟩ := sample hm zmem omem ord
      have lo := (compareM agr omem).1
      have up := (agr z (sh hz) (0,1) omem).2.2
      simp only [ev,zero_mul,zero_add] at lo up
      exact (h1 B n r m _ agr).mpr (good t ht (lo.mp hm) (up.mp hk))
    by_cases h : n ∈ samples E
    · exact step n (fun _ _ _ _ => Iff.rfl) (tests n h hn)
    · have ne : n ≠ 4 := fun e => h (mem_insert.mpr (.inl e))
      apply step (n-1)
      · intro p hp q hq
        by_contra e
        exact h (mem_insert.mpr (.inr (mem_image.mpr ⟨(p,q),mem_product.mpr ⟨hp,hq⟩,
          orderChange hn e⟩)))
      · intro t _ lo up
        exact ih (n-1) (by omega) (by omega) lo up

/-- Match an ordered pair of natural summands to its smaller integer entry. -/
private lemma pairCount {T : Set ℕ} {j : ℕ} (hn : 3 < n) (hT : IsUlam n T)
    (ih : ∀ x : ℕ, x < j → 1 ≤ x → (x ∈ T ↔ hit B n x)) :
    Set.ncard {p : ℕ × ℕ | p.1 ∈ T ∧ p.2 ∈ T ∧ p.1 < p.2 ∧ p.1+p.2 = j} = 1 ↔
    ∃! x, way B n j x := by
  let P := {p : ℕ × ℕ | p.1 ∈ T ∧ p.2 ∈ T ∧ p.1 < p.2 ∧ p.1+p.2 = j}
  have f : ∀ p ∈ P, way B n j p.1 := by
    rintro ⟨x,y⟩ ⟨hx,hy,hxy,hs⟩
    change x ∈ T at hx
    change y ∈ T at hy
    change x < y at hxy
    change x+y = j at hs
    have xpos := hT.2.2.1 x hx
    have hx1 : 1 ≤ x := by
      rcases xpos with e | e
      · omega
      · exact le_trans (by omega : 1 ≤ n) e
    have eq : (j : ℤ) - x = y := by omega
    exact ⟨by change 1 ≤ (x : ℤ); omega,by change (x : ℤ) < j-x; omega,
      (ih x (by omega) hx1).mp hx,by change hit B n ((j : ℤ) - x); rw [eq]; exact (ih y (by omega) (by omega)).mp hy⟩
  have g : ∀ x : ℤ, way B n j x → ∃ p ∈ P, (p.1 : ℤ) = x := by
    rintro x ⟨hx,hxy,hb,hb'⟩
    let a := x.toNat
    let b := ((j : ℤ)-x).toNat
    have ha : (a : ℤ) = x := by unfold a;omega
    have hq : (b : ℤ) = (j : ℤ)-x := by unfold b;omega
    have at' := (ih a (by omega) (by omega)).mpr (ha.symm ▸ hb)
    have bt := (ih b (by omega) (by omega)).mpr (by rw [hq];exact hb')
    exact ⟨(a,b),⟨at',bt,show a < b by omega,show a+b=j by omega⟩,ha⟩
  change P.ncard = 1 ↔ _
  rw [Set.ncard_eq_one]
  constructor
  · rintro ⟨p,hp⟩
    obtain ⟨h,uniq⟩ := Set.eq_singleton_iff_unique_mem.mp hp
    refine ⟨_,f p h,?_⟩
    intro x hx
    obtain ⟨q,hq,e⟩ := g x hx
    rw [← e,uniq q hq]
  · rintro ⟨x,hx,uniq⟩
    obtain ⟨p,hp,e⟩ := g x hx
    refine ⟨p,Set.eq_singleton_iff_unique_mem.mpr ⟨hp,?_⟩⟩
    intro q hq
    have h := uniq _ (f q hq)
    have hq' := hq.2.2.2
    have hp' := hp.2.2.2
    exact Prod.ext (by omega) (by omega)


private lemma recurrence {T : Set ℕ} (hn : 3 < n) (hT : IsUlam n T) (j : ℕ)
    (ih : ∀ x : ℕ, x < j → 1 ≤ x → (x ∈ T ↔ hit B n x)) :
    j ∈ T ↔ if (j : ℤ) ≤ n then (j : ℤ) = 1 ∨ (j : ℤ) = n else ∃! x, way B n j x := by
  by_cases h : j ≤ n
  · rw [if_pos (by omega : (j : ℤ) ≤ n)]
    constructor
    · intro ht
      have := hT.2.2.1 j ht
      omega
    · rintro (e|e)
      · rw [show j = 1 by omega]; exact hT.1
      · rw [show j = n by omega]; exact hT.2.1
  · rw [if_neg (by omega : ¬(j : ℤ) ≤ n), hT.2.2.2 j (by omega)]
    exact pairCount hn hT ih

/-- For any affine prefix and any family of Ulam sets the finite test is
necessary as well as sufficient. No assumption on endpoint order is needed. -/
theorem prefix_iff (h1 : H1) (T : ℕ → Set ℕ) (ht : ∀ n, 2 ≤ n → IsUlam n (T n))
    (z : ℤ × ℤ) (hz : z ∈ anchors B) :
    (∀ n : ℕ, 3 < n → ∀ j : ℕ, 1 ≤ j → (j : ℤ) ≤ ev n z + 1 →
      (j ∈ T n ↔ hit B n j)) ↔
    (∀ n ∈ samples (events (shifts (anchors B))), 3 < n →
      ∀ p ∈ events (shifts (anchors B)), 1 ≤ ev n p → ev n p ≤ ev n z + 1 →
      test B n (ev n p)) := by
  constructor
  · intro full n _ hn p _ lo up
    have e : ((ev n p).toNat : ℤ) = ev n p := by omega
    apply test_iff.mpr
    have h := full n hn (ev n p).toNat (by omega) (by omega)
    have w := h.symm.trans (recurrence hn (ht n (by omega)) _
      (fun x hx h1 => full n hn x h1 (by omega)))
    rw [e] at w
    exact w
  · intro checks n hn j hj hu
    induction j using Nat.strong_induction_on with
    | h j ih =>
      have hr : rule B n j := sweep h1 _ hz (fun r hr hr3 p hp lo up =>
        test_iff.mp (checks r hr hr3 p hp lo up)) hn (by omega) hu
      exact (recurrence hn (ht n (by omega)) j (fun x hx h => ih x hx h (by omega))).trans hr.symm

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a349465.main := by
  intro h1 h2 S a b c d hu hs T ht k n hn m hm hk
  let B := (range (k+1)).image (fun i => ((a i,b i),(c i,d i)))
  have hz : (c k,d k) ∈ anchors B := (ends (B := B) (b := ((a k,b k),(c k,d k)))
    (mem_image.mpr ⟨k,mem_range.mpr (by omega),rfl⟩)).2
  have eq : (m.toNat : ℤ) = m := by omega
  have hr := (prefix_iff h1 T ht _ hz).mpr (h2 S a b c d hu hs k)
    n hn m.toNat (by omega) (by rw [eq];exact hk)
  rw [eq] at hr
  have hleft : (∃ u ∈ T n, (u : ℤ) = m) ↔ m.toNat ∈ T n := by
    constructor
    · rintro ⟨u,h,e⟩
      rwa [show m.toNat = u by omega]
    · exact fun h => ⟨_,h,eq⟩
  rw [hleft,hr]
  simp [hit,B,ev]

end OMA.R_oeis_a349465_R1
