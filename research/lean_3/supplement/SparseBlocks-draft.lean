import OMAStatements.S_mo_295408
open OMA.S_mo_295408 Finset
namespace OMA.SparseBlocks
private def bag {α β : Type} [Fintype α] (f : α → β) : Multiset β := univ.val.map f

private theorem bag_map {α β γ : Type} [Fintype α] (f : α → β) (g : β → γ) :
    (bag f).map g = bag (fun i => g (f i)) := by simp [bag, Multiset.map_map]

private theorem count_positions (xs : List ℕ) (u : ℕ) :
    (∑ i : Fin xs.length, if xs.get i = u then 1 else 0) = xs.count u := by
  have h := Multiset.count_map xs.get (univ : Finset (Fin xs.length)).val u
  rw [Fin.univ_val_map, List.ofFn_get, ← Finset.filter_val] at h
  rw [Multiset.coe_count, Finset.card_val] at h
  rw [Finset.sum_boole]
  simpa only [Nat.cast_id,eq_comm] using h.symm

private theorem count_row (xs : List ℕ) {k : ℕ} (f : Fin xs.length → Fin k) (j : Fin k) (u : ℕ) :
    (partAt xs f j).count u = ∑ i ∈ univ.filter (fun i => f i = j), if xs.get i = u then 1 else 0 := by
  rw [partAt, Multiset.count_map, Finset.sum_boole]
  simp only [Nat.cast_id]
  rw [← Finset.filter_val]
  congr 1
  ext i
  simp [eq_comm]

private theorem partition_data {k b u : ℕ} {xs : List ℕ} {P : Multiset (Multiset ℕ)}
    (hp : P ∈ equalPartitions xs k b) :
    P.card = k ∧ (∀ s ∈ P, s.card = b ∧ ∀ w ∈ s, w ∈ xs) ∧
      (P.map (Multiset.count u)).sum = xs.count u := by
  classical
  obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hp
  have blocks := (Finset.mem_filter.mp hf).2
  refine ⟨by simp, ?_, ?_⟩
  · intro s hs
    obtain ⟨j,_,rfl⟩ := Multiset.mem_map.mp hs
    refine ⟨blocks j, ?_⟩
    intro w hw
    obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp hw
    exact List.get_mem xs i
  · change ((bag (partAt xs f)).map (Multiset.count u)).sum = _
    rw [bag_map]
    change (∑ j, (partAt xs f j).count u) = _
    simp_rw [count_row]
    rw [Finset.sum_fiberwise, count_positions]

private theorem bag_count {α : Type} [Fintype α] (f : α → ℕ) (u : ℕ) :
    (bag f).count u = Fintype.card {i // f i = u} := by
  classical
  rw [bag, Multiset.count_map, ← Finset.filter_val, Finset.card_val, Fintype.card_subtype]
  congr 1
  ext i
  simp [eq_comm]

private theorem realize {k b : ℕ} (xs : List ℕ) (A : Fin k × Fin b → ℕ)
    (colors : bag A = (xs : Multiset ℕ)) :
    bag (fun i => bag (fun j => A (i,j))) ∈ equalPartitions xs k b := by
  classical
  have source : bag xs.get = (xs : Multiset ℕ) := by rw [bag, Fin.univ_val_map, List.ofFn_get]
  have same (u : ℕ) : Fintype.card {z // xs.get z = u} = Fintype.card {z // A z = u} := by
    rw [← bag_count, ← bag_count, colors, source]
  let fibers (u : ℕ) := Fintype.equivOfCardEq (same u)
  let e := Equiv.ofFiberEquiv fibers
  have compat (i : Fin xs.length) : A (e i) = xs.get i := Equiv.ofFiberEquiv_map fibers _
  let f (z : Fin xs.length) := (e z).1
  have roweq (i : Fin k) : partAt xs f i = bag (fun j => A (i,j)) := by
    let emb : Fin b ↪ Fin xs.length :=
      ⟨fun j => e.symm (i,j), fun _ _ he => (Prod.mk.inj (e.symm.injective he)).2⟩
    have fiber : univ.map emb = univ.filter (fun z => f z = i) := by
      ext z
      simp only [mem_map, mem_univ, true_and, mem_filter]
      constructor
      · rintro ⟨j,rfl⟩
        change (e (e.symm (i,j))).1 = i
        rw [Equiv.apply_symm_apply]
      · intro hz
        refine ⟨(e z).2, ?_⟩
        apply e.injective
        change e (e.symm (i,(e z).2)) = e z
        rw [Equiv.apply_symm_apply]
        exact Prod.ext hz.symm rfl
    rw [partAt, ← fiber, Finset.map_val, Multiset.map_map]
    apply Multiset.map_congr rfl
    intro j _
    change xs.get (e.symm (i,j)) = A (i,j)
    simpa using (compat (e.symm (i,j))).symm
  apply mem_image.mpr
  refine ⟨f, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
  · intro j
    rw [roweq]
    simp [bag]
  · change bag (partAt xs f) = _
    rw [funext roweq]


private def rowBag {k b : ℕ} (A : Fin k × Fin b → ℕ) (i : Fin k) := bag (fun j => A (i,j))
private def partitionRows {k b : ℕ} (A : Fin k × Fin b → ℕ) := bag (rowBag A)

private theorem bagcount_sum {α : Type} [Fintype α] (f : α → ℕ) (x : ℕ) :
    (bag f).count x = ∑ i, if f i = x then 1 else 0 := by
  classical
  rw [bag, Multiset.count_map, ← Finset.filter_val, Finset.card_val, Finset.sum_boole]
  congr 1
  ext i
  simp [eq_comm]

private theorem total_count {k b : ℕ} (A : Fin k × Fin b → ℕ) (x : ℕ) :
    ((partitionRows A).map (Multiset.count x)).sum = (bag A).count x := by
  rw [partitionRows,bag_map]
  change ∑ i, (rowBag A i).count x = _
  simp only [rowBag,bagcount_sum,Fintype.sum_prod_type]

private theorem count_sum (P : Multiset (Multiset ℕ)) (u : ℕ) :
    P.sum.count u = (P.map (Multiset.count u)).sum := by
  induction P using Multiset.induction_on with
  | empty => simp
  | cons a P ih => simp [ih]

private theorem enumerate {α : Type} (s : Multiset α) {n : ℕ} (h : s.card = n) :
    ∃ f : Fin n → α, bag f = s := by
  subst n
  induction s using Quotient.inductionOn with
  | _ l =>
    change ∃ f : Fin l.length → α, bag f = (l : Multiset α)
    exact ⟨l.get, by rw [bag, Fin.univ_val_map, List.ofFn_get]⟩

private theorem mem_iff (xs : List ℕ) (k b : ℕ) (P : Multiset (Multiset ℕ)) :
    P ∈ equalPartitions xs k b ↔
      P.card = k ∧ (∀ r ∈ P, r.card = b) ∧ P.sum = (xs : Multiset ℕ) := by
  constructor
  · intro h
    obtain ⟨hc,hr,_⟩ := partition_data (u := 0) h
    refine ⟨hc, fun r h => (hr r h).1, ?_⟩
    ext x
    rw [count_sum]
    simpa only [Multiset.coe_count, Nat.cast_id] using (partition_data (u := x) h).2.2
  · rintro ⟨hc,hr,hs⟩
    obtain ⟨f,hf⟩ := enumerate P hc
    have rowmem (i : Fin k) : f i ∈ P := by rw [←hf]; simp [bag]
    choose g hg using fun i => enumerate (f i) (hr (f i) (rowmem i))
    let A : Fin k × Fin b → ℕ := fun ij => g ij.1 ij.2
    have hrows : partitionRows A = P := by
      change bag (fun i => bag (g i)) = P
      simpa only [hg] using hf
    have hcol : bag A = (xs : Multiset ℕ) := by
      ext x
      rw [←total_count, hrows, ←count_sum, hs]
    rw [←hrows]
    exact realize xs A hcol

private def strip (u : ℕ) (r : Multiset ℕ) := r.filter (· ≠ u)
private def pad (u b : ℕ) (r : Multiset ℕ) := r + Multiset.replicate (b - r.card) u
private def clean (P : Multiset (Multiset ℕ)) := P.filter (· ≠ 0)

private theorem split_strip (u : ℕ) (r : Multiset ℕ) :
    strip u r + Multiset.replicate (r.count u) u = r := by
  simpa [strip, Multiset.filter_eq'] using Multiset.filter_add_not (fun x => x ≠ u) r

private theorem split_clean (P : Multiset (Multiset ℕ)) :
    clean P + Multiset.replicate (P.count 0) 0 = P := by
  simpa [clean, Multiset.filter_eq'] using Multiset.filter_add_not (fun r => r ≠ 0) P

private theorem of_strip_card {u : ℕ} {a b : Multiset ℕ} (hs : strip u a = strip u b)
    (hc : a.card = b.card) : a = b := by
  have ha := congrArg Multiset.card (split_strip u a)
  have hb := congrArg Multiset.card (split_strip u b)
  simp only [Multiset.card_add, Multiset.card_replicate] at ha hb
  have hcnt : a.count u = b.count u := by rw [hs] at ha; omega
  calc
    _ = _ := (split_strip u a).symm
    _ = _ := by rw [hs,hcnt]
    _ = _ := split_strip u b

private theorem strip_add (u : ℕ) (a b : Multiset ℕ) :
    strip u (a+b) = strip u a + strip u b := Multiset.filter_add _ _ _

private theorem strip_rep (u k : ℕ) : strip u (Multiset.replicate k u) = 0 := by
  induction k with
  | zero => simp [strip]
  | succ k ih => simpa [strip, Multiset.replicate_succ] using ih

private theorem strip_pad (u b : ℕ) (r : Multiset ℕ) : strip u (pad u b r) = strip u r := by
  simp [pad, strip_add, strip_rep]

private theorem pad_strip (u b : ℕ) (r : Multiset ℕ) (hc : r.card = b) :
    pad u b (strip u r) = r := by
  have hh := congrArg Multiset.card (split_strip u r)
  simp only [Multiset.card_add, Multiset.card_replicate] at hh
  have h : b - (strip u r).card = r.count u := by omega
  rw [pad,h,split_strip]

private theorem card_pad (u b : ℕ) (r : Multiset ℕ) (h : r.card ≤ b) :
    (pad u b r).card = b := by simp [pad]; omega

private theorem strip_sum (u : ℕ) (P : Multiset (Multiset ℕ)) :
    strip u P.sum = (P.map (strip u)).sum := by
  induction P using Multiset.induction_on with
  | empty => simp [strip]
  | cons a P ih => simp [strip_add, ih]

private theorem clean_sum (P : Multiset (Multiset ℕ)) : (clean P).sum = P.sum := by
  have h := congrArg Multiset.sum (split_clean P)
  simpa using h

private theorem card_le_total (P : Multiset (Multiset ℕ)) (hn : ∀ r ∈ P, r ≠ 0) :
    P.card ≤ P.sum.card := by
  induction P using Multiset.induction_on with
  | empty => simp
  | cons r P ih =>
    have hr : r ≠ 0 := hn r (by simp)
    have hc : 0 < r.card := Multiset.card_pos.mpr hr
    have hh := ih (fun s hs => hn s (by simp [hs]))
    simp only [Multiset.card_cons, Multiset.sum_cons, Multiset.card_add]
    omega

private theorem part_le_sum {P : Multiset (Multiset ℕ)} {r : Multiset ℕ} (hr : r ∈ P) :
    r ≤ P.sum := by
  obtain ⟨T, rfl⟩ := Multiset.exists_cons_of_mem hr
  simp

private theorem card_sum (P : Multiset (Multiset ℕ)) (k b : ℕ) (hk : P.card = k)
    (hb : ∀ s ∈ P, s.card = b) : P.sum.card = k*b := by
  subst k
  induction P using Multiset.induction_on with
  | empty => simp
  | cons r P ih =>
    have hr := hb r (by simp)
    have hh := ih (fun s hs => hb s (by simp [hs]))
    simp [hh, hr, Nat.add_mul, Nat.add_comm]

private def skeleton (u : ℕ) (P : Multiset (Multiset ℕ)) := clean (P.map (strip u))
private def expand (u k b : ℕ) (S : Multiset (Multiset ℕ)) :=
  (S + Multiset.replicate (k - S.card) 0).map (pad u b)

private def Core (u : ℕ) (xs : List ℕ) :=
  {S : Multiset (Multiset ℕ) // S.sum = strip u (xs : Multiset ℕ) ∧ ∀ r ∈ S, r ≠ 0}

private theorem toCore {u k b : ℕ} {xs : List ℕ} {P : Multiset (Multiset ℕ)}
    (hp : P ∈ equalPartitions xs k b) : ∃ c : Core u xs, c.val = skeleton u P := by
  refine ⟨⟨skeleton u P, ?_, ?_⟩, rfl⟩
  · rw [skeleton, clean_sum, ←strip_sum, ((mem_iff xs k b P).1 hp).2.2]
  · intro r hr
    exact (Multiset.mem_filter.mp hr).2

private theorem core_stripped {xs : List ℕ} {u : ℕ} (C : Core u xs) {r : Multiset ℕ}
    (hr : r ∈ C.val) : strip u r = r := by
  apply Multiset.filter_eq_self.mpr
  intro x hx hxu
  subst x
  have hh := Multiset.mem_of_le (part_le_sum hr) hx
  rw [C.property.1] at hh
  exact (Multiset.mem_filter.mp hh).2 rfl

private theorem restore_padded {u k b : ℕ} {S : Multiset (Multiset ℕ)}
    (hs : ∀ r ∈ S, strip u r = r) :
    (expand u k b S).map (strip u) = S + Multiset.replicate (k - S.card) 0 := by
  let B := S + Multiset.replicate (k - S.card) 0
  change (B.map (pad u b)).map (strip u) = B
  rw [Multiset.map_map]
  calc
    _ = B.map id := by
      apply Multiset.map_congr rfl
      intro r hr
      change strip u (pad u b r) = r
      rw [strip_pad]
      rcases Multiset.mem_add.mp hr with hr | hr
      · exact hs r hr
      · obtain rfl := Multiset.eq_of_mem_replicate hr
        simp [strip]
    _ = _ := Multiset.map_id B

private theorem expand_mem {k b u : ℕ} {xs : List ℕ} (C : Core u xs)
    (hlen : xs.length = k*b) (hk : (strip u (xs : Multiset ℕ)).card ≤ k)
    (hb : (strip u (xs : Multiset ℕ)).card ≤ b) :
    expand u k b C.val ∈ equalPartitions xs k b := by
  let S := C.val
  let B := S + Multiset.replicate (k-S.card) 0
  have small : S.card ≤ k := (card_le_total S C.property.2).trans (C.property.1 ▸ hk)
  have sizeB : B.card = k := by simp [B]; omega
  have cardP : (expand u k b S).card = k := by simpa [expand] using sizeB
  have sumB : B.sum = (strip u (xs : Multiset ℕ)) := by simpa [B,S] using C.property.1
  have sizes : ∀ r ∈ expand u k b S, r.card = b := by
    intro r hr
    obtain ⟨s,hs,rfl⟩ := Multiset.mem_map.mp hr
    apply card_pad
    have le : s.card ≤ B.sum.card := Multiset.card_le_card (part_le_sum hs)
    rw [sumB] at le
    exact le.trans hb
  apply (mem_iff xs k b _).2
  refine ⟨cardP,sizes,of_strip_card (u := u) ?_ ?_⟩
  · rw [strip_sum, restore_padded (fun r hr => core_stripped C hr)]
    exact sumB
  · simpa only [Multiset.coe_card,←hlen] using card_sum _ k b cardP sizes

private theorem compress_expand {k b u : ℕ} {xs : List ℕ} (C : Core u xs) :
    skeleton u (expand u k b C.val) = C.val := by
  rw [skeleton, restore_padded (fun r hr => core_stripped C hr), clean, Multiset.filter_add]
  rw [Multiset.filter_eq_self.mpr C.property.2]
  suffices hh : (Multiset.replicate (k-C.val.card) (0 : Multiset ℕ)).filter (· ≠ 0) = 0 by simp [hh]
  generalize k-C.val.card = n
  induction n with
  | zero => simp
  | succ n ih => simp [Multiset.replicate_succ, ih]

private theorem expand_compress {k b u : ℕ} {xs : List ℕ}
    {P : Multiset (Multiset ℕ)} (hp : P ∈ equalPartitions xs k b) :
    expand u k b (skeleton u P) = P := by
  let B := P.map (strip u)
  have data := (mem_iff xs k b P).1 hp
  have sz : B.card = k := by simpa [B] using data.1
  have h := congrArg Multiset.card (split_clean B)
  simp only [Multiset.card_add, Multiset.card_replicate] at h
  have hc : k - (clean B).card = B.count 0 := by omega
  change ((clean B + Multiset.replicate (k - (clean B).card) 0).map (pad u b)) = P
  rw [hc,split_clean]
  change ((P.map (strip u)).map (pad u b)) = P
  rw [Multiset.map_map]
  calc
    _ = P.map id := by
      apply Multiset.map_congr rfl
      intro r hr
      exact pad_strip u b r (data.2.1 r hr)
    _ = _ := Multiset.map_id P

private noncomputable def coreEquiv {k b u : ℕ} {xs : List ℕ} (hlen : xs.length = k*b)
    (hk : (strip u (xs : Multiset ℕ)).card ≤ k) (hb : (strip u (xs : Multiset ℕ)).card ≤ b) :
    ↥(equalPartitions xs k b) ≃ Core u xs where
  toFun P := (toCore (u := u) P.property).choose
  invFun C := ⟨expand u k b C.val,expand_mem C hlen hk hb⟩
  left_inv P := Subtype.ext (by rw [(toCore (u := u) P.property).choose_spec, expand_compress P.property])
  right_inv C := Subtype.ext (by rw [(toCore (u := u) (expand_mem C hlen hk hb)).choose_spec,compress_expand])

theorem equality_of_few_exceptions {k b u : ℕ} {xs : List ℕ} (hlen : xs.length = k*b)
    (hk : ((xs : Multiset ℕ).filter (· ≠ u)).card ≤ k)
    (hb : ((xs : Multiset ℕ).filter (· ≠ u)).card ≤ b) :
    countPartitions xs k b = countPartitions xs b k := by
  have e := (coreEquiv (u := u) hlen hk hb).trans
    (coreEquiv (u := u) (k := b) (b := k) (by simpa [Nat.mul_comm] using hlen) hb hk).symm
  simpa [countPartitions] using Fintype.card_congr e

#print axioms equality_of_few_exceptions
end OMA.SparseBlocks
