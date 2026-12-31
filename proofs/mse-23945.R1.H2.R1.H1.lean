import OMAReductions.R_mse_23945_R1_H2_R1

-- Step mse-23945.R1.H2.R1.H1: hypothesis H1 of reduction mse-23945.R1.H2.R1
-- Kelly's Theorem (1957): finite trees on |V| >= 5 vertices are reconstructible from their vertex-deleted deck.
-- Credit: @chenyangsu

namespace Kelly

open Finset

/-! ### Section 1: Canonical Rooted Trees (`CTree`) -/

inductive CTree : Type
  | node (cs : List CTree) : CTree

theorem CTree.ind {P : CTree → Prop}
    (h : ∀ cs : List CTree, (∀ c ∈ cs, P c) → P (.node cs)) : ∀ t : CTree, P t
  | .node cs => h cs (fun c _hc => CTree.ind h c)
termination_by t => sizeOf t
decreasing_by
  have h1 : sizeOf c < sizeOf cs := List.sizeOf_lt_of_mem _hc
  simp_wf
  omega

def CTree.toDyck : CTree → List Bool
  | .node cs => true :: (cs.flatMap CTree.toDyck ++ [false])

private lemma toDyck_head (t : CTree) : ∃ l, t.toDyck = true :: l := by
  cases t with
  | node cs => exact ⟨cs.flatMap CTree.toDyck ++ [false], by simp [CTree.toDyck]⟩

private lemma toDyck_prefix :
    ∀ (t₁ t₂ : CTree) (r₁ r₂ : List Bool),
      t₁.toDyck ++ r₁ = t₂.toDyck ++ r₂ → t₁ = t₂ ∧ r₁ = r₂ := by
  intro t₁
  induction t₁ using CTree.ind with
  | h cs₁ ih =>
    have hlist : ∀ (l₁ l₂ : List CTree) (r₁ r₂ : List Bool),
        (∀ c ∈ l₁, ∀ t₂ r₁ r₂, c.toDyck ++ r₁ = t₂.toDyck ++ r₂ → c = t₂ ∧ r₁ = r₂) →
        l₁.flatMap CTree.toDyck ++ (false :: r₁) = l₂.flatMap CTree.toDyck ++ (false :: r₂) →
        l₁ = l₂ ∧ r₁ = r₂ := by
      intro l₁
      induction l₁ with
      | nil =>
        intro l₂ r₁ r₂ _ heq
        cases l₂ with
        | nil =>
          simp only [List.flatMap_nil, List.nil_append, List.cons.injEq, true_and] at heq
          exact ⟨rfl, heq⟩
        | cons c₂ rest₂ =>
          obtain ⟨l, hl⟩ := toDyck_head c₂
          simp [hl] at heq
      | cons c₁ rest₁ ih₁ =>
        intro l₂ r₁ r₂ hc heq
        cases l₂ with
        | nil =>
          obtain ⟨l, hl⟩ := toDyck_head c₁
          simp [hl] at heq
        | cons c₂ rest₂ =>
          simp only [List.flatMap_cons, List.append_assoc] at heq
          have h1 := hc c₁ (List.mem_cons_self ..) c₂
            (rest₁.flatMap CTree.toDyck ++ false :: r₁)
            (rest₂.flatMap CTree.toDyck ++ false :: r₂) heq
          have h2 := ih₁ rest₂ r₁ r₂ (fun c hcm => hc c (List.mem_cons_of_mem _ hcm)) h1.2
          exact ⟨by rw [h1.1, h2.1], h2.2⟩
    intro t₂ r₁ r₂ heq
    cases t₂ with
    | node cs₂ =>
      simp only [CTree.toDyck, List.cons_append, List.append_assoc, List.cons.injEq,
        true_and] at heq
      have h := hlist cs₁ cs₂ r₁ r₂ ih heq
      exact ⟨congrArg CTree.node h.1, h.2⟩

private def bitsToNat : List Bool → ℕ
  | [] => 1
  | b :: bs => 2 * bitsToNat bs + if b then 1 else 0

private lemma bitsToNat_pos (l : List Bool) : 1 ≤ bitsToNat l := by
  induction l with
  | nil => simp [bitsToNat]
  | cons b bs ih => simp only [bitsToNat]; split_ifs <;> omega

private lemma bitsToNat_injective : Function.Injective bitsToNat := by
  intro l₁
  induction l₁ with
  | nil =>
    intro l₂ h
    cases l₂ with
    | nil => rfl
    | cons b bs =>
      have := bitsToNat_pos bs
      simp only [bitsToNat] at h
      split_ifs at h <;> omega
  | cons b₁ bs₁ ih =>
    intro l₂ h
    cases l₂ with
    | nil =>
      have := bitsToNat_pos bs₁
      simp only [bitsToNat] at h
      split_ifs at h <;> omega
    | cons b₂ bs₂ =>
      simp only [bitsToNat] at h
      have hb : b₁ = b₂ := by cases b₁ <;> cases b₂ <;> simp_all <;> omega
      subst hb
      have hbs : bs₁ = bs₂ := ih (by split_ifs at h <;> omega)
      rw [hbs]

private lemma encode_injective : Function.Injective (fun t : CTree => bitsToNat t.toDyck) := by
  intro t₁ t₂ h
  have h1 := bitsToNat_injective h
  exact (toDyck_prefix t₁ t₂ [] [] (by simpa using h1)).1

instance : LinearOrder CTree :=
  LinearOrder.lift' (fun t : CTree => bitsToNat t.toDyck) encode_injective

instance : DecidableEq CTree :=
  encode_injective.decidableEq

def mkNode (s : Multiset CTree) : CTree :=
  .node (s.sort (· ≤ ·))

def children : CTree → Multiset CTree
  | .node cs => ↑cs

@[simp] lemma children_mkNode (s : Multiset CTree) : children (mkNode s) = s := by
  unfold mkNode children
  exact Multiset.sort_eq s (· ≤ ·)

lemma mkNode_inj {s₁ s₂ : Multiset CTree} : mkNode s₁ = mkNode s₂ ↔ s₁ = s₂ := by
  constructor
  · intro h
    have := congrArg children h
    simpa using this
  · intro h; rw [h]

def CTree.IsCanon : CTree → Prop
  | .node cs => .node cs = mkNode (↑cs) ∧ ∀ c ∈ cs, c.IsCanon

lemma isCanon_mkNode {s : Multiset CTree} (hs : ∀ c ∈ s, c.IsCanon) : (mkNode s).IsCanon := by
  unfold mkNode
  rw [CTree.IsCanon]
  refine ⟨?_, ?_⟩
  · change CTree.node (s.sort (· ≤ ·)) = mkNode (↑(s.sort (· ≤ ·)))
    rw [Multiset.sort_eq s (· ≤ ·)]
    rfl
  · intro c hc
    have hmem : c ∈ s := by
      have : c ∈ (↑(s.sort (· ≤ ·)) : Multiset CTree) := hc
      rwa [Multiset.sort_eq s (· ≤ ·)] at this
    exact hs c hmem

lemma mkNode_children {t : CTree} (ht : t.IsCanon) : mkNode (children t) = t := by
  cases t with
  | node cs =>
    rw [CTree.IsCanon] at ht
    exact ht.1.symm

lemma isCanon_child {t c : CTree} (ht : t.IsCanon) (hc : c ∈ children t) : c.IsCanon := by
  cases t with
  | node cs =>
    rw [CTree.IsCanon] at ht
    exact ht.2 c hc

def CTree.leaf : CTree := .node []

lemma isCanon_leaf : CTree.leaf.IsCanon := by
  rw [CTree.leaf, CTree.IsCanon]
  simp [mkNode]

lemma mkNode_zero : mkNode 0 = CTree.leaf := by
  unfold mkNode CTree.leaf
  simp

def CTree.size : CTree → ℕ
  | .node cs => 1 + (cs.map CTree.size).sum

lemma size_eq_children (t : CTree) : t.size = 1 + ((children t).map CTree.size).sum := by
  cases t with
  | node cs =>
    simp only [CTree.size, children, ← Multiset.sum_coe, ← Multiset.map_coe]

lemma size_mkNode (s : Multiset CTree) : (mkNode s).size = 1 + (s.map CTree.size).sum := by
  rw [size_eq_children, children_mkNode]

lemma size_pos (t : CTree) : 1 ≤ t.size := by
  cases t with
  | node cs => simp [CTree.size]

lemma size_eq_one_iff {t : CTree} : t.size = 1 ↔ t = CTree.leaf := by
  cases t with
  | node cs =>
    simp only [CTree.size, CTree.leaf, CTree.node.injEq]
    constructor
    · intro h
      have h0 : (cs.map CTree.size).sum = 0 := by omega
      cases cs with
      | nil => rfl
      | cons c rest =>
        simp only [List.map_cons, List.sum_cons] at h0
        have := size_pos c
        omega
    · rintro rfl; simp

lemma size_child_lt {t c : CTree} (hc : c ∈ children t) : c.size < t.size := by
  rw [size_eq_children t]
  have hle : c.size ≤ ((children t).map CTree.size).sum :=
    Multiset.single_le_sum (fun _ _ => Nat.zero_le _) c.size (Multiset.mem_map_of_mem _ hc)
  omega

def CTree.depthSum : CTree → ℕ
  | .node cs => (cs.map fun c => c.depthSum + c.size).sum

lemma depthSum_eq_children (t : CTree) :
    t.depthSum = ((children t).map fun c => c.depthSum + c.size).sum := by
  cases t with
  | node cs =>
    simp only [CTree.depthSum, children, ← Multiset.sum_coe, ← Multiset.map_coe]

lemma depthSum_mkNode (s : Multiset CTree) :
    (mkNode s).depthSum = (s.map fun c => c.depthSum + c.size).sum := by
  rw [depthSum_eq_children, children_mkNode]

def CTree.plus (t : CTree) : CTree := mkNode {t}

lemma isCanon_plus {t : CTree} (ht : t.IsCanon) : (CTree.plus t).IsCanon := by
  apply isCanon_mkNode
  intro c hc
  simp only [Multiset.mem_singleton] at hc
  exact hc ▸ ht

lemma size_plus (t : CTree) : (CTree.plus t).size = t.size + 1 := by
  rw [CTree.plus, size_mkNode]
  simp [Nat.add_comm]

lemma depthSum_plus (t : CTree) : (CTree.plus t).depthSum = t.depthSum + t.size := by
  rw [CTree.plus, depthSum_mkNode]
  simp

lemma plus_inj {t₁ t₂ : CTree} : CTree.plus t₁ = CTree.plus t₂ ↔ t₁ = t₂ := by
  unfold CTree.plus
  rw [mkNode_inj]
  simp

def CTree.rootDeg (t : CTree) : ℕ := (children t).card

lemma rootDeg_mkNode (s : Multiset CTree) : (mkNode s).rootDeg = s.card := by
  simp [CTree.rootDeg]

lemma rootDeg_plus (t : CTree) : (CTree.plus t).rootDeg = 1 := by
  simp [CTree.plus, CTree.rootDeg]

def CTree.IsPath : CTree → Prop
  | .node [] => True
  | .node [c] => c.IsPath
  | .node (_ :: _ :: _) => False

lemma isPath_leaf : CTree.leaf.IsPath := trivial

lemma isPath_plus_iff {t : CTree} : (CTree.plus t).IsPath ↔ t.IsPath := by
  unfold CTree.plus mkNode
  have hs : ({t} : Multiset CTree).sort (· ≤ ·) = [t] := by simp
  rw [hs]
  rfl

lemma isPath_unique : ∀ {t₁ t₂ : CTree}, t₁.IsCanon → t₂.IsCanon →
    t₁.IsPath → t₂.IsPath → t₁.size = t₂.size → t₁ = t₂ := by
  intro t₁
  induction t₁ using CTree.ind with
  | h cs₁ ih =>
    intro t₂ h1 h2 hp1 hp2 hsz
    cases cs₁ with
    | nil =>
      have : t₂.size = 1 := by simpa [CTree.size] using hsz.symm
      exact (size_eq_one_iff.mp this).symm
    | cons c₁ rest₁ =>
      cases rest₁ with
      | nil =>
        cases t₂ with
        | node cs₂ =>
          cases cs₂ with
          | nil =>
            have := size_pos c₁
            simp [CTree.size] at hsz
            omega
          | cons c₂ rest₂ =>
            cases rest₂ with
            | nil =>
              rw [CTree.IsCanon] at h1 h2
              have hc1 : c₁.IsCanon := h1.2 c₁ (List.mem_cons_self ..)
              have hc2 : c₂.IsCanon := h2.2 c₂ (List.mem_cons_self ..)
              have hsz' : c₁.size = c₂.size := by
                simp [CTree.size] at hsz; omega
              have hceq := ih c₁ (List.mem_cons_self ..) hc1 hc2 hp1 hp2 hsz'
              rw [hceq]
            | cons _ _ => exact False.elim hp2
      | cons _ _ => exact False.elim hp1

private lemma sum_sq_le_sq_sum (l : List ℕ) :
    (l.map fun x => x * x).sum ≤ l.sum * l.sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 : (x + xs.sum) * (x + xs.sum) = x * x + xs.sum * xs.sum + 2 * x * xs.sum := by ring
    omega

private lemma sum_sq_add_two_le_sq_sum (l : List ℕ) (hlen : 2 ≤ l.length)
    (hpos : ∀ x ∈ l, 1 ≤ x) :
    (l.map fun x => x * x).sum + 2 ≤ l.sum * l.sum := by
  cases l with
  | nil => simp at hlen
  | cons a rest =>
    cases rest with
    | nil => simp at hlen
    | cons b rest' =>
      have ha : 1 ≤ a := hpos a (by simp)
      have hb : 1 ≤ b := hpos b (by simp)
      have hrest := sum_sq_le_sq_sum rest'
      have hab : 2 ≤ 2 * a * b := by nlinarith
      simp only [List.map_cons, List.sum_cons]
      have hexp : (a + (b + rest'.sum)) * (a + (b + rest'.sum)) =
          a * a + b * b + rest'.sum * rest'.sum + 2 * a * b + 2 * (a + b) * rest'.sum := by ring
      omega

lemma depthSum_le_and_eq : ∀ (t : CTree),
    2 * t.depthSum ≤ t.size * (t.size - 1) ∧
    (2 * t.depthSum = t.size * (t.size - 1) ↔ t.IsPath) := by
  intro t
  induction t using CTree.ind with
  | h cs ih =>
    cases cs with
    | nil => simp [CTree.depthSum, CTree.size, CTree.IsPath]
    | cons c rest =>
      cases rest with
      | nil =>
        have hc := ih c (List.mem_cons_self ..)
        have hpos := size_pos c
        simp only [CTree.depthSum, CTree.size, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil, add_zero, CTree.IsPath]
        have h1 : (1 + c.size) * (1 + c.size - 1) = c.size * (c.size - 1) + 2 * c.size := by
          cases hs : c.size with
          | zero => omega
          | succ k => simp [Nat.add_comm, Nat.mul_add, Nat.add_mul]; ring
        rw [h1]
        constructor
        · omega
        · rw [← hc.2]; omega
      | cons c₂ rest' =>
        simp only [CTree.IsPath, iff_false]
        have hsum_le : ∀ l : List CTree, (∀ x ∈ l, 2 * x.depthSum ≤ x.size * (x.size - 1)) →
            2 * (l.map fun x => x.depthSum + x.size).sum ≤
              (l.map fun x => x.size * x.size).sum + (l.map CTree.size).sum := by
          intro l hl
          induction l with
          | nil => simp
          | cons x xs ihx =>
            have hx := hl x (by simp)
            have hxs := ihx (fun y hy => hl y (by simp [hy]))
            have hpx := size_pos x
            have hmul : x.size * (x.size - 1) + x.size = x.size * x.size := by
              cases hs : x.size with
              | zero => omega
              | succ k => simp only [Nat.add_sub_cancel]; ring
            simp only [List.map_cons, List.sum_cons]
            omega
        let l := c :: c₂ :: rest'
        have h1 := hsum_le l (fun x hx => (ih x hx).1)
        have h2 := sum_sq_add_two_le_sq_sum (l.map CTree.size) (by simp [l])
          (fun x hx => by
            obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
            exact size_pos y)
        rw [List.map_map] at h2
        have hS_eq : (CTree.node l).size - 1 = (l.map CTree.size).sum := by
          simp [CTree.size]
        have hsz_eq : (CTree.node l).size * ((CTree.node l).size - 1) =
            (l.map CTree.size).sum * (l.map CTree.size).sum + (l.map CTree.size).sum := by
          rw [hS_eq]
          simp only [CTree.size]
          ring
        have hd_eq : (CTree.node l).depthSum = (l.map fun x => x.depthSum + x.size).sum := by
          simp [CTree.depthSum]
        have hlt : 2 * (CTree.node l).depthSum < (CTree.node l).size * ((CTree.node l).size - 1) := by
          rw [hsz_eq, hd_eq]
          have h2' : (l.map fun x => x.size * x.size).sum + 2 ≤
              (l.map CTree.size).sum * (l.map CTree.size).sum := h2
          omega
        exact ⟨Nat.le_of_lt hlt, Nat.ne_of_lt hlt⟩

def CTree.deleteLeaves : CTree → Multiset CTree
  | .node cs =>
    (cs.attach.map fun ⟨c, _⟩ =>
      let s : Multiset CTree := ↑cs
      if c = CTree.leaf then {mkNode (s.erase c)}
      else (CTree.deleteLeaves c).map fun c' => mkNode (c' ::ₘ s.erase c)).sum

lemma deleteLeaves_eq_bind (t : CTree) :
    t.deleteLeaves = (children t).bind fun c =>
      if c = CTree.leaf then {mkNode ((children t).erase c)}
      else c.deleteLeaves.map fun c' => mkNode (c' ::ₘ (children t).erase c) := by
  cases t with
  | node cs =>
    let f : CTree → Multiset CTree := fun c =>
      if c = CTree.leaf then {mkNode ((↑cs : Multiset CTree).erase c)}
      else c.deleteLeaves.map fun c' => mkNode (c' ::ₘ (↑cs : Multiset CTree).erase c)
    have h1 : (CTree.node cs).deleteLeaves = (cs.attach.map fun x => f x.1).sum := by
      simp [CTree.deleteLeaves, f]
    have h2 : (cs.attach.map fun x => f x.1) = cs.map f := List.attach_map_val
    rw [h1, h2]
    have hsum : ∀ (l : List CTree) (g : CTree → Multiset CTree),
        (l.map g).sum = (↑l : Multiset CTree).bind g := by
      intro l g
      induction l with
      | nil => simp
      | cons a rest ih =>
        rw [List.map_cons, List.sum_cons, ih]
        change g a + (↑rest : Multiset CTree).bind g = (a ::ₘ (↑rest : Multiset CTree)).bind g
        rw [Multiset.cons_bind]
    exact hsum cs f

lemma deleteLeaves_mkNode (s : Multiset CTree) :
    (mkNode s).deleteLeaves = s.bind fun c =>
      if c = CTree.leaf then {mkNode (s.erase c)}
      else c.deleteLeaves.map fun c' => mkNode (c' ::ₘ s.erase c) := by
  rw [deleteLeaves_eq_bind, children_mkNode]

lemma deleteLeaves_leaf : CTree.leaf.deleteLeaves = 0 := by
  rw [deleteLeaves_eq_bind]
  simp [CTree.leaf, children]

lemma deleteLeaves_plus {t : CTree} (ht : 2 ≤ t.size) :
    (CTree.plus t).deleteLeaves = t.deleteLeaves.map CTree.plus := by
  rw [CTree.plus, deleteLeaves_mkNode]
  have hne : t ≠ CTree.leaf := fun h => by rw [h] at ht; simp [CTree.leaf, CTree.size] at ht
  simp only [Multiset.singleton_bind, if_neg hne, Multiset.erase_singleton]
  rfl

lemma deleteLeaves_card_pos : ∀ {t : CTree}, 2 ≤ t.size → 0 < t.deleteLeaves.card := by
  intro t
  induction t using CTree.ind with
  | h cs ih =>
    intro hsz
    cases cs with
    | nil => simp [CTree.size] at hsz
    | cons c rest =>
      rw [deleteLeaves_eq_bind]
      have hmem : c ∈ children (CTree.node (c :: rest)) := by simp [children]
      by_cases hleaf : c = CTree.leaf
      · rw [Multiset.card_pos_iff_exists_mem]
        refine ⟨mkNode ((children (CTree.node (c :: rest))).erase c), ?_⟩
        rw [Multiset.mem_bind]
        exact ⟨c, hmem, by simp [hleaf]⟩
      · have hc2 : 2 ≤ c.size := by
          have := size_pos c
          have : c.size ≠ 1 := fun h => hleaf (size_eq_one_iff.mp h)
          omega
        obtain ⟨c', hc'⟩ := Multiset.card_pos_iff_exists_mem.mp (ih c (by simp) hc2)
        rw [Multiset.card_pos_iff_exists_mem]
        refine ⟨mkNode (c' ::ₘ (children (CTree.node (c :: rest))).erase c), ?_⟩
        rw [Multiset.mem_bind]
        exact ⟨c, hmem, by simp [hleaf, Multiset.mem_map]; exact ⟨c', hc', rfl⟩⟩

lemma mem_deleteLeaves_props : ∀ {t : CTree}, t.IsCanon → ∀ {t' : CTree}, t' ∈ t.deleteLeaves →
    t'.IsCanon ∧ t'.size + 1 = t.size ∧
    t.depthSum ≤ t'.depthSum + (t.size - 1) ∧
    (¬ t.IsPath → t.depthSum < t'.depthSum + (t.size - 1)) := by
  intro t
  induction t using CTree.ind with
  | h cs ih =>
    intro hcan t' ht'
    rw [deleteLeaves_eq_bind, Multiset.mem_bind] at ht'
    obtain ⟨c, hc_mem, ht'_in⟩ := ht'
    have hcmem_list : c ∈ cs := hc_mem
    have hcan_c : c.IsCanon := isCanon_child hcan hc_mem
    let rem : Multiset CTree := (children (CTree.node cs)).erase c
    have hs_split : children (CTree.node cs) = c ::ₘ rem :=
      (Multiset.cons_erase hc_mem).symm
    by_cases hleaf : c = CTree.leaf
    · rw [if_pos hleaf, Multiset.mem_singleton] at ht'_in
      subst ht'_in
      change (mkNode rem).IsCanon ∧ (mkNode rem).size + 1 = (CTree.node cs).size ∧
        (CTree.node cs).depthSum ≤ (mkNode rem).depthSum + ((CTree.node cs).size - 1) ∧
        (¬ (CTree.node cs).IsPath → (CTree.node cs).depthSum < (mkNode rem).depthSum + ((CTree.node cs).size - 1))
      have hcan' : (mkNode rem).IsCanon :=
        isCanon_mkNode fun b hb => isCanon_child hcan (Multiset.mem_of_mem_erase hb)
      have hsz' : (mkNode rem).size + 1 = (CTree.node cs).size := by
        rw [size_mkNode, size_eq_children (CTree.node cs), hs_split, Multiset.map_cons,
          Multiset.sum_cons, hleaf]
        simp [CTree.leaf, CTree.size]
        omega
      have hd_eq : (CTree.node cs).depthSum = (mkNode rem).depthSum + 1 := by
        rw [depthSum_mkNode, depthSum_eq_children (CTree.node cs), hs_split, Multiset.map_cons,
          Multiset.sum_cons, hleaf]
        simp [CTree.leaf, CTree.depthSum, CTree.size]
        omega
      have hsz_ge2 : 2 ≤ (CTree.node cs).size := by
        have := size_pos (mkNode rem)
        omega
      refine ⟨hcan', hsz', by omega, fun hnp => ?_⟩
      have hsz_ge3 : 3 ≤ (CTree.node cs).size := by
        by_contra hlt
        have hsz2 : (CTree.node cs).size = 2 := by omega
        have her : (mkNode rem).size = 1 := by omega
        have her_leaf := size_eq_one_iff.mp her
        have her0 : rem = 0 := by
          have hch := congrArg children her_leaf
          rw [children_mkNode] at hch
          exact hch
        have hcs_single : children (CTree.node cs) = {c} := by
          rw [hs_split, her0]; rfl
        cases cs with
        | nil => simp [children] at hcs_single
        | cons x rest =>
          cases rest with
          | nil =>
            have hxc : x = c := by simpa [children] using hcs_single
            exact hnp (by simp [CTree.IsPath, hxc, hleaf, CTree.leaf])
          | cons y rest' =>
            have hcard := congrArg Multiset.card hcs_single
            simp [children] at hcard
      omega
    · rw [if_neg hleaf, Multiset.mem_map] at ht'_in
      obtain ⟨c', hc', rfl⟩ := ht'_in
      change (mkNode (c' ::ₘ rem)).IsCanon ∧ (mkNode (c' ::ₘ rem)).size + 1 = (CTree.node cs).size ∧
        (CTree.node cs).depthSum ≤ (mkNode (c' ::ₘ rem)).depthSum + ((CTree.node cs).size - 1) ∧
        (¬ (CTree.node cs).IsPath → (CTree.node cs).depthSum < (mkNode (c' ::ₘ rem)).depthSum + ((CTree.node cs).size - 1))
      have hih := ih c hcmem_list hcan_c hc'
      have hcan' : (mkNode (c' ::ₘ rem)).IsCanon := by
        apply isCanon_mkNode
        intro b hb
        rcases Multiset.mem_cons.mp hb with rfl | hb'
        · exact hih.1
        · exact isCanon_child hcan (Multiset.mem_of_mem_erase hb')
      have hsz' : (mkNode (c' ::ₘ rem)).size + 1 = (CTree.node cs).size := by
        rw [size_mkNode, size_eq_children (CTree.node cs), hs_split]
        simp only [Multiset.map_cons, Multiset.sum_cons]
        omega
      have hd_diff : (CTree.node cs).depthSum + c'.depthSum + c'.size =
          (mkNode (c' ::ₘ rem)).depthSum + c.depthSum + c.size := by
        rw [depthSum_mkNode, depthSum_eq_children (CTree.node cs), hs_split]
        simp only [Multiset.map_cons, Multiset.sum_cons]
        omega
      have hrem_nonneg : c.size ≤ (CTree.node cs).size - 1 := by
        rw [size_eq_children (CTree.node cs), hs_split, Multiset.map_cons, Multiset.sum_cons]
        omega
      refine ⟨hcan', hsz', by omega, fun hnp => ?_⟩
      by_cases hc_path : c.IsPath
      · have hrem_pos : 0 < (rem.map CTree.size).sum := by
          by_contra h0
          have h0' : (rem.map CTree.size).sum = 0 := by omega
          have her0 : rem = 0 := by
            by_contra hne
            obtain ⟨b, hb⟩ := Multiset.exists_mem_of_ne_zero hne
            have hle := Multiset.single_le_sum (fun _ _ => Nat.zero_le _) b.size
              (Multiset.mem_map_of_mem _ hb)
            have := size_pos b
            omega
          have hcs_single : children (CTree.node cs) = {c} := by rw [hs_split, her0]; rfl
          cases cs with
          | nil => simp [children] at hcs_single
          | cons x rest =>
            cases rest with
            | nil =>
              have hxc : x = c := by simpa [children] using hcs_single
              exact hnp (by simp [CTree.IsPath, hxc, hc_path])
            | cons y rest' =>
              have hcard := congrArg Multiset.card hcs_single
              simp [children] at hcard
        have hstrict_sz : c.size < (CTree.node cs).size - 1 := by
          rw [size_eq_children (CTree.node cs), hs_split, Multiset.map_cons, Multiset.sum_cons]
          omega
        omega
      · have := hih.2.2.2 hc_path
        omega

/-- Unordered pair as a 2-element multiset. -/
def mpair (a b : CTree) : Multiset CTree := a ::ₘ b ::ₘ 0

lemma mpair_comm (a b : CTree) : mpair a b = mpair b a := Multiset.cons_swap a b 0

@[simp] lemma mem_mpair {a b z : CTree} : z ∈ mpair a b ↔ z = a ∨ z = b := by
  simp [mpair]

/-- Pure pair reconstruction lemma (solves both Bicentroidal Subcase 1c and Unicentroidal Subcase 2b). -/
def pairDeck (A B : CTree) : Multiset (Multiset CTree) :=
  A.deleteLeaves.map (fun A' => mpair B (CTree.plus A')) +
  B.deleteLeaves.map (fun B' => mpair A (CTree.plus B'))

lemma pairDeck_reconstruct {m : ℕ} (hm : 2 ≤ m)
    {A₁ B₁ A₂ B₂ : CTree}
    (hA₁ : A₁.IsCanon) (hB₁ : B₁.IsCanon) (hA₂ : A₂.IsCanon) (hB₂ : B₂.IsCanon)
    (hsA₁ : A₁.size = m) (hsB₁ : B₁.size = m) (hsA₂ : A₂.size = m) (hsB₂ : B₂.size = m)
    (hnp₁ : ¬ (A₁.IsPath ∧ B₁.IsPath)) (hnp₂ : ¬ (A₂.IsPath ∧ B₂.IsPath))
    (hdeck : pairDeck A₁ B₁ = pairDeck A₂ B₂) :
    mpair A₁ B₁ = mpair A₂ B₂ := by
  have hplus_gt : ∀ {X Y : CTree}, X.IsCanon → Y.IsCanon → X.size = m → Y.size = m →
      ¬ (X.IsPath ∧ Y.IsPath) →
      ∀ X' ∈ X.deleteLeaves, min X.depthSum Y.depthSum < (CTree.plus X').depthSum := by
    intro X Y hX hY hsX hsY hnp X' hX'
    have hp := mem_deleteLeaves_props hX hX'
    rw [depthSum_plus, show X'.size = X.size - 1 by omega]
    by_cases hXp : X.IsPath
    · have hYp : ¬ Y.IsPath := fun h => hnp ⟨hXp, h⟩
      have hXd := (depthSum_le_and_eq X).2.mpr hXp
      have hYd_le := (depthSum_le_and_eq Y).1
      have hYd_ne : 2 * Y.depthSum ≠ Y.size * (Y.size - 1) := mt (depthSum_le_and_eq Y).2.mp hYp
      have hYltX : Y.depthSum < X.depthSum := by rw [hsX] at hXd; rw [hsY] at hYd_le hYd_ne; omega
      have : X.depthSum ≤ X'.depthSum + (X.size - 1) := hp.2.2.1
      omega
    · have := hp.2.2.2 hXp
      omega
  have flat_mem : ∀ (X Y t : CTree),
      t ∈ (pairDeck X Y).bind id ↔
        (t = Y ∧ 0 < X.deleteLeaves.card) ∨
        (∃ X' ∈ X.deleteLeaves, t = CTree.plus X') ∨
        (t = X ∧ 0 < Y.deleteLeaves.card) ∨
        (∃ Y' ∈ Y.deleteLeaves, t = CTree.plus Y') := by
    intro X Y t
    simp only [pairDeck, Multiset.mem_bind, Multiset.mem_add, Multiset.mem_map,
      id_eq, Multiset.card_pos_iff_exists_mem]
    constructor
    · rintro ⟨p, (⟨X', hX', rfl⟩ | ⟨Y', hY', rfl⟩), ht⟩
      · simp only [mem_mpair] at ht
        rcases ht with rfl | rfl
        · exact Or.inl ⟨rfl, ⟨X', hX'⟩⟩
        · exact Or.inr (Or.inl ⟨X', hX', rfl⟩)
      · simp only [mem_mpair] at ht
        rcases ht with rfl | rfl
        · exact Or.inr (Or.inr (Or.inl ⟨rfl, ⟨Y', hY'⟩⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨Y', hY', rfl⟩))
    · rintro (⟨rfl, ⟨X', hX'⟩⟩ | ⟨X', hX', rfl⟩ | ⟨rfl, ⟨Y', hY'⟩⟩ | ⟨Y', hY', rfl⟩)
      · exact ⟨mpair t (CTree.plus X'), Or.inl ⟨X', hX', rfl⟩, by simp⟩
      · exact ⟨mpair Y (CTree.plus X'), Or.inl ⟨X', hX', rfl⟩, by simp⟩
      · exact ⟨mpair t (CTree.plus Y'), Or.inr ⟨Y', hY', rfl⟩, by simp⟩
      · exact ⟨mpair X (CTree.plus Y'), Or.inr ⟨Y', hY', rfl⟩, by simp⟩
  have hposA₁ : 0 < A₁.deleteLeaves.card := deleteLeaves_card_pos (by omega)
  have hposB₁ : 0 < B₁.deleteLeaves.card := deleteLeaves_card_pos (by omega)
  have hposA₂ : 0 < A₂.deleteLeaves.card := deleteLeaves_card_pos (by omega)
  have hposB₂ : 0 < B₂.deleteLeaves.card := deleteLeaves_card_pos (by omega)
  let s₁ := min A₁.depthSum B₁.depthSum
  let s₂ := min A₂.depthSum B₂.depthSum
  have hmin_le : ∀ t ∈ (pairDeck A₁ B₁).bind id, s₁ ≤ t.depthSum := by
    intro t ht
    rw [flat_mem] at ht
    rcases ht with ⟨rfl, _⟩ | ⟨X', hX', rfl⟩ | ⟨rfl, _⟩ | ⟨Y', hY', rfl⟩
    · exact min_le_right _ _
    · exact Nat.le_of_lt (hplus_gt hA₁ hB₁ hsA₁ hsB₁ hnp₁ X' hX')
    · exact min_le_left _ _
    · rw [show s₁ = min B₁.depthSum A₁.depthSum from min_comm _ _]
      exact Nat.le_of_lt (hplus_gt hB₁ hA₁ hsB₁ hsA₁ (fun h => hnp₁ ⟨h.2, h.1⟩) Y' hY')
  have hmin_le₂ : ∀ t ∈ (pairDeck A₂ B₂).bind id, s₂ ≤ t.depthSum := by
    intro t ht
    rw [flat_mem] at ht
    rcases ht with ⟨rfl, _⟩ | ⟨X', hX', rfl⟩ | ⟨rfl, _⟩ | ⟨Y', hY', rfl⟩
    · exact min_le_right _ _
    · exact Nat.le_of_lt (hplus_gt hA₂ hB₂ hsA₂ hsB₂ hnp₂ X' hX')
    · exact min_le_left _ _
    · rw [show s₂ = min B₂.depthSum A₂.depthSum from min_comm _ _]
      exact Nat.le_of_lt (hplus_gt hB₂ hA₂ hsB₂ hsA₂ (fun h => hnp₂ ⟨h.2, h.1⟩) Y' hY')
  have hs_eq : s₁ = s₂ := by
    have hA₁_mem : A₁ ∈ (pairDeck A₁ B₁).bind id := (flat_mem _ _ _).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, hposB₁⟩)))
    have hB₁_mem : B₁ ∈ (pairDeck A₁ B₁).bind id := (flat_mem _ _ _).mpr (Or.inl ⟨rfl, hposA₁⟩)
    have hA₂_mem : A₂ ∈ (pairDeck A₂ B₂).bind id := (flat_mem _ _ _).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, hposB₂⟩)))
    have hB₂_mem : B₂ ∈ (pairDeck A₂ B₂).bind id := (flat_mem _ _ _).mpr (Or.inl ⟨rfl, hposA₂⟩)
    have h21 : s₂ ≤ s₁ := le_min (hmin_le₂ A₁ (hdeck ▸ hA₁_mem)) (hmin_le₂ B₁ (hdeck ▸ hB₁_mem))
    have h12 : s₁ ≤ s₂ := le_min (hmin_le A₂ (hdeck.symm ▸ hA₂_mem)) (hmin_le B₂ (hdeck.symm ▸ hB₂_mem))
    omega
  have hmin_set : ∀ (X Y : CTree) (hX : X.IsCanon) (hY : Y.IsCanon) (hsX : X.size = m)
      (hsY : Y.size = m) (hnp : ¬ (X.IsPath ∧ Y.IsPath)) (hposX : 0 < X.deleteLeaves.card)
      (hposY : 0 < Y.deleteLeaves.card) (t : CTree),
      (t ∈ (pairDeck X Y).bind id ∧ t.depthSum = min X.depthSum Y.depthSum) ↔
      (t = X ∧ X.depthSum = min X.depthSum Y.depthSum) ∨
      (t = Y ∧ Y.depthSum = min X.depthSum Y.depthSum) := by
    intro X Y hX hY hsX hsY hnp hposX hposY t
    constructor
    · rintro ⟨ht, htd⟩
      rw [flat_mem] at ht
      rcases ht with ⟨rfl, _⟩ | ⟨X', hX', rfl⟩ | ⟨rfl, _⟩ | ⟨Y', hY', rfl⟩
      · exact Or.inr ⟨rfl, htd⟩
      · exact absurd htd (Nat.ne_of_gt (hplus_gt hX hY hsX hsY hnp X' hX'))
      · exact Or.inl ⟨rfl, htd⟩
      · have hgt := hplus_gt hY hX hsY hsX (fun h => hnp ⟨h.2, h.1⟩) Y' hY'
        rw [min_comm] at hgt
        exact absurd htd (Nat.ne_of_gt hgt)
    · rintro (⟨rfl, htd⟩ | ⟨rfl, htd⟩)
      · exact ⟨(flat_mem _ _ _).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, hposY⟩))), htd⟩
      · exact ⟨(flat_mem _ _ _).mpr (Or.inl ⟨rfl, hposX⟩), htd⟩
  have heq_min : ∀ t : CTree,
      ((t = A₁ ∧ A₁.depthSum = s₁) ∨ (t = B₁ ∧ B₁.depthSum = s₁)) ↔
      ((t = A₂ ∧ A₂.depthSum = s₂) ∨ (t = B₂ ∧ B₂.depthSum = s₂)) := by
    intro t
    have h1 := hmin_set A₁ B₁ hA₁ hB₁ hsA₁ hsB₁ hnp₁ hposA₁ hposB₁ t
    have h2 := hmin_set A₂ B₂ hA₂ hB₂ hsA₂ hsB₂ hnp₂ hposA₂ hposB₂ t
    change ((t = A₁ ∧ A₁.depthSum = min A₁.depthSum B₁.depthSum) ∨
        (t = B₁ ∧ B₁.depthSum = min A₁.depthSum B₁.depthSum)) ↔
      ((t = A₂ ∧ A₂.depthSum = min A₂.depthSum B₂.depthSum) ∨
        (t = B₂ ∧ B₂.depthSum = min A₂.depthSum B₂.depthSum))
    rw [← h1, ← h2, hdeck]
    have hseq' : min A₁.depthSum B₁.depthSum = min A₂.depthSum B₂.depthSum := hs_eq
    rw [hseq']
  have recover_other : ∀ {R₀ Y₁ Y₂ : CTree},
      R₀.IsCanon → Y₁.IsCanon → Y₂.IsCanon →
      R₀.size = m → Y₁.size = m → Y₂.size = m →
      ¬ (R₀.IsPath ∧ Y₁.IsPath) → ¬ (R₀.IsPath ∧ Y₂.IsPath) →
      pairDeck R₀ Y₁ = pairDeck R₀ Y₂ →
      R₀.depthSum = min R₀.depthSum Y₁.depthSum →
      Y₁ = Y₂ := by
    intro R₀ Y₁ Y₂ hR₀ hY₁ hY₂ hsR₀ hsY₁ hsY₂ hnp₁' hnp₂' hdk hRmin
    have hposR : 0 < R₀.deleteLeaves.card := deleteLeaves_card_pos (by omega)
    have hno_R : ∀ {Y : CTree}, Y.IsCanon → Y.size = m → ¬ (R₀.IsPath ∧ Y.IsPath) →
        R₀.depthSum = min R₀.depthSum Y.depthSum →
        ∀ X' ∈ R₀.deleteLeaves, CTree.plus X' ≠ R₀ := by
      intro Y hY hsY hnp hmin X' hX' heq
      have hgt := hplus_gt hR₀ hY hsR₀ hsY hnp X' hX'
      rw [heq, ← hmin] at hgt
      omega
    have hmin₂ : R₀.depthSum = min R₀.depthSum Y₂.depthSum := by
      have h1 : min R₀.depthSum Y₁.depthSum ≤ min R₀.depthSum Y₂.depthSum := by
        have hposY₂ : 0 < Y₂.deleteLeaves.card := deleteLeaves_card_pos (by omega)
        have hRmem : R₀ ∈ (pairDeck R₀ Y₂).bind id :=
          (flat_mem _ _ _).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, hposY₂⟩)))
        have hY₂mem : Y₂ ∈ (pairDeck R₀ Y₂).bind id :=
          (flat_mem _ _ _).mpr (Or.inl ⟨rfl, hposR⟩)
        have hle : ∀ t ∈ (pairDeck R₀ Y₁).bind id, min R₀.depthSum Y₁.depthSum ≤ t.depthSum := by
          intro t ht
          rw [flat_mem] at ht
          rcases ht with ⟨rfl, _⟩ | ⟨X', hX', rfl⟩ | ⟨rfl, _⟩ | ⟨Y', hY', rfl⟩
          · exact min_le_right _ _
          · exact Nat.le_of_lt (hplus_gt hR₀ hY₁ hsR₀ hsY₁ hnp₁' X' hX')
          · exact min_le_left _ _
          · rw [min_comm]
            exact Nat.le_of_lt (hplus_gt hY₁ hR₀ hsY₁ hsR₀ (fun h => hnp₁' ⟨h.2, h.1⟩) Y' hY')
        exact le_min (hle R₀ (hdk ▸ hRmem)) (hle Y₂ (hdk ▸ hY₂mem))
      have hleR : min R₀.depthSum Y₂.depthSum ≤ R₀.depthSum := min_le_left _ _
      omega
    have hfilter : ∀ (Y : CTree), Y.IsCanon → Y.size = m → ¬ (R₀.IsPath ∧ Y.IsPath) →
        R₀.depthSum = min R₀.depthSum Y.depthSum →
        (pairDeck R₀ Y).filter (fun p => R₀ ∉ p) =
          if Y = R₀ then 0 else R₀.deleteLeaves.map (fun X' => mpair Y (CTree.plus X')) := by
      intro Y hY hsY hnp hmin
      unfold pairDeck
      rw [Multiset.filter_add]
      have h2 : (Y.deleteLeaves.map (fun Y' => mpair R₀ (CTree.plus Y'))).filter
          (fun p => R₀ ∉ p) = 0 := by
        rw [Multiset.eq_zero_iff_forall_notMem]
        intro p hp
        rw [Multiset.mem_filter] at hp
        obtain ⟨Y', _, rfl⟩ := Multiset.mem_map.mp hp.1
        exact hp.2 (mem_mpair.mpr (Or.inl rfl))
      rw [h2, add_zero]
      split_ifs with hYR
      · subst hYR
        rw [Multiset.eq_zero_iff_forall_notMem]
        intro p hp
        rw [Multiset.mem_filter] at hp
        obtain ⟨X', _, rfl⟩ := Multiset.mem_map.mp hp.1
        exact hp.2 (mem_mpair.mpr (Or.inl rfl))
      · rw [Multiset.filter_eq_self]
        intro p hp
        obtain ⟨X', hX', rfl⟩ := Multiset.mem_map.mp hp
        rw [mem_mpair, not_or]
        exact ⟨Ne.symm hYR, (hno_R hY hsY hnp hmin X' hX').symm⟩
    have hf1 := hfilter Y₁ hY₁ hsY₁ hnp₁' hRmin
    have hf2 := hfilter Y₂ hY₂ hsY₂ hnp₂' hmin₂
    have hfeq : (if Y₁ = R₀ then (0 : Multiset (Multiset CTree))
          else R₀.deleteLeaves.map (fun X' => mpair Y₁ (CTree.plus X'))) =
        (if Y₂ = R₀ then 0
          else R₀.deleteLeaves.map (fun X' => mpair Y₂ (CTree.plus X'))) := by
      rw [← hf1, ← hf2, hdk]
    by_cases hY1R : Y₁ = R₀ <;> by_cases hY2R : Y₂ = R₀
    · exact hY1R.trans hY2R.symm
    · rw [if_pos hY1R, if_neg hY2R] at hfeq
      have hc := congrArg Multiset.card hfeq
      simp only [Multiset.card_zero, Multiset.card_map] at hc
      omega
    · rw [if_neg hY1R, if_pos hY2R] at hfeq
      have hc := congrArg Multiset.card hfeq
      simp only [Multiset.card_zero, Multiset.card_map] at hc
      omega
    · rw [if_neg hY1R, if_neg hY2R] at hfeq
      have hbind := congrArg (fun M : Multiset (Multiset CTree) => M.bind id) hfeq
      have hflat : ∀ Y : CTree,
          (R₀.deleteLeaves.map (fun X' => mpair Y (CTree.plus X'))).bind id =
            Multiset.replicate R₀.deleteLeaves.card Y + R₀.deleteLeaves.map CTree.plus := by
        intro Y
        induction R₀.deleteLeaves using Multiset.induction with
        | empty => simp
        | cons x xs ihx =>
          rw [Multiset.map_cons, Multiset.cons_bind, id_eq, ihx, Multiset.card_cons,
            Multiset.replicate_succ, Multiset.map_cons, mpair]
          simp only [Multiset.cons_add, Multiset.zero_add]
          rw [Multiset.add_cons, Multiset.cons_swap]
      rw [hflat Y₁, hflat Y₂] at hbind
      have hrep := add_right_cancel hbind
      have hmem : Y₁ ∈ Multiset.replicate R₀.deleteLeaves.card Y₂ := by
        rw [← hrep]
        exact Multiset.mem_replicate.mpr ⟨Nat.ne_of_gt hposR, rfl⟩
      exact (Multiset.mem_replicate.mp hmem).2
  have hAB1 : A₁.depthSum = s₁ ∨ B₁.depthSum = s₁ := by
    rcases min_choice A₁.depthSum B₁.depthSum with h | h
    · exact Or.inl h.symm
    · exact Or.inr h.symm
  rcases hAB1 with hA1m | hB1m
  · have h2 := (heq_min A₁).mp (Or.inl ⟨rfl, hA1m⟩)
    rcases h2 with ⟨hA1A2, _⟩ | ⟨hA1B2, _⟩
    · subst hA1A2
      have hB := recover_other hA₁ hB₁ hB₂ hsA₁ hsB₁ hsB₂ hnp₁ hnp₂ hdeck hA1m
      rw [hB]
    · subst hA1B2
      have hdeck' : pairDeck A₁ B₁ = pairDeck A₁ A₂ := by
        rw [hdeck]; unfold pairDeck; rw [add_comm]
      have hB := recover_other hA₁ hB₁ hA₂ hsA₁ hsB₁ hsA₂ hnp₁
        (fun h => hnp₂ ⟨h.2, h.1⟩) hdeck' hA1m
      rw [hB, mpair_comm]
  · have h2 := (heq_min B₁).mp (Or.inr ⟨rfl, hB1m⟩)
    have hdeckL : pairDeck B₁ A₁ = pairDeck A₂ B₂ := by
      rw [← hdeck]; unfold pairDeck; rw [add_comm]
    rcases h2 with ⟨hB1A2, _⟩ | ⟨hB1B2, _⟩
    · subst hB1A2
      have hA := recover_other hB₁ hA₁ hB₂ hsB₁ hsA₁ hsB₂
        (fun h => hnp₁ ⟨h.2, h.1⟩) hnp₂ hdeckL (by rw [min_comm]; exact hB1m)
      rw [hA, mpair_comm]
    · subst hB1B2
      have hdeck' : pairDeck B₁ A₁ = pairDeck B₁ A₂ := by
        rw [hdeckL]; unfold pairDeck; rw [add_comm]
      have hA := recover_other hB₁ hA₁ hA₂ hsB₁ hsA₁ hsA₂
        (fun h => hnp₁ ⟨h.2, h.1⟩) (fun h => hnp₂ ⟨h.2, h.1⟩) hdeck'
        (by rw [min_comm]; exact hB1m)
      rw [hA]

end Kelly

/-! ### Section 2: Pure `CTree` Reconstruction for All Centroid Cases -/

namespace Kelly

lemma deleteLeaves_injective {t₁ t₂ : CTree}
    (h₁ : t₁.IsCanon) (h₂ : t₂.IsCanon)
    (hd₁ : 2 ≤ t₁.rootDeg) (hd₂ : 2 ≤ t₂.rootDeg)
    (hdel : t₁.deleteLeaves = t₂.deleteLeaves) :
    t₁ = t₂ := by
  let L : CTree → ℕ := fun c => if c = CTree.leaf then 1 else c.deleteLeaves.card
  have hL_pos : ∀ c : CTree, 1 ≤ L c := by
    intro c
    dsimp [L]
    split_ifs with hc
    · omega
    · have h2 : 2 ≤ c.size := by
        have := size_pos c
        have : c.size ≠ 1 := fun h => hc (size_eq_one_iff.mp h)
        omega
      exact deleteLeaves_card_pos h2
  have hcard_eq : ∀ t : CTree, t.deleteLeaves.card = ((children t).map L).sum := by
    intro t
    rw [deleteLeaves_eq_bind, Multiset.card_bind]
    congr 1
    apply Multiset.map_congr rfl
    intro c _
    dsimp [L]
    split_ifs <;> simp
  have hcount_formula : ∀ (t : CTree), t.IsCanon → ∀ (R : CTree),
      (t.deleteLeaves.bind children).count R + L R * (children t).count R =
        t.deleteLeaves.card * (children t).count R +
        (((children t).filter (fun c => c.size = R.size + 1)).map
          (fun c => c.deleteLeaves.count R)).sum := by
    intro t ht R
    have hstep : ∀ c ∈ children t,
        ((if c = CTree.leaf then {mkNode ((children t).erase c)}
          else c.deleteLeaves.map fun c' => mkNode (c' ::ₘ (children t).erase c)).bind children).count R +
        (if c = R then L c else 0) =
        L c * (children t).count R +
          (if c.size = R.size + 1 then c.deleteLeaves.count R else 0) := by
      intro c hc
      have hcan_c : c.IsCanon := isCanon_child ht hc
      have her_cnt : ((children t).erase c).count R + (if c = R then 1 else 0) = (children t).count R := by
        have hcons := (Multiset.cons_erase hc).symm
        have hcnt := congrArg (Multiset.count R) hcons
        rw [Multiset.count_cons] at hcnt
        by_cases hcr : c = R
        · subst hcr; simp at hcnt ⊢; exact hcnt.symm
        · simp [hcr, Ne.symm hcr] at hcnt ⊢
      have hcnt_zero_of_ne : c.size ≠ R.size + 1 → c.deleteLeaves.count R = 0 := by
        intro hne
        rw [Multiset.count_eq_zero]
        intro hmem
        have := (mem_deleteLeaves_props hcan_c hmem).2.1
        omega
      by_cases hleaf : c = CTree.leaf
      · rw [if_pos hleaf]
        simp only [Multiset.singleton_bind, children_mkNode]
        have hLc : L c = 1 := by simp [L, hleaf]
        have hdel0 : c.deleteLeaves.count R = 0 := by rw [hleaf, deleteLeaves_leaf]; simp
        rw [hLc, one_mul]
        by_cases hcr : c = R
        · subst hcr
          have hne : c.size ≠ c.size + 1 := Nat.ne_of_lt (Nat.lt_succ_self _)
          simp only [↓reduceIte, hne] at her_cnt ⊢; omega
        · by_cases hsz : c.size = R.size + 1 <;>
            simp only [hcr, hsz, ↓reduceIte, hdel0] at her_cnt ⊢ <;> omega
      · rw [if_neg hleaf]
        have hLc : L c = c.deleteLeaves.card := by simp [L, hleaf]
        have hbind_cnt : ∀ (M : Multiset CTree) (S : Multiset CTree),
            ((M.map fun c' => mkNode (c' ::ₘ S)).bind children).count R =
              M.count R + M.card * S.count R := by
          intro M S
          induction M using Multiset.induction with
          | empty => simp
          | cons x xs ihx =>
            simp only [Multiset.map_cons, Multiset.cons_bind, children_mkNode,
              Multiset.count_add, Multiset.count_cons, Multiset.card_cons, ihx]
            split_ifs <;> ring
        rw [hbind_cnt c.deleteLeaves ((children t).erase c), hLc]
        have hmul : c.deleteLeaves.card * ((children t).erase c).count R +
            (if c = R then c.deleteLeaves.card else 0) =
            c.deleteLeaves.card * (children t).count R := by
          split_ifs with hcr
          · have : ((children t).erase c).count R + 1 = (children t).count R := by
              simpa [hcr] using her_cnt
            rw [← this, Nat.mul_add, Nat.mul_one]
          · have : ((children t).erase c).count R = (children t).count R := by
              simpa [hcr] using her_cnt
            rw [this, add_zero]
        by_cases hcr : c = R
        · subst hcr
          have hne : c.size ≠ c.size + 1 := Nat.ne_of_lt (Nat.lt_succ_self _)
          have hz := hcnt_zero_of_ne hne
          simp only [↓reduceIte, hne, hz] at hmul ⊢; omega
        · by_cases hsz : c.size = R.size + 1
          · simp only [hcr, hsz, ↓reduceIte] at hmul ⊢; omega
          · have hz := hcnt_zero_of_ne hsz
            simp only [hcr, hsz, ↓reduceIte, hz] at hmul ⊢; omega
    have hsum_step : ∀ (s : Multiset CTree) (f g : CTree → ℕ),
        (∀ c ∈ s, f c = g c) → (s.map f).sum = (s.map g).sum := by
      intro s f g hfg
      rw [Multiset.map_congr rfl hfg]
    have hsum_add : ∀ (s : Multiset CTree) (f g : CTree → ℕ),
        (s.map fun c => f c + g c).sum = (s.map f).sum + (s.map g).sum := by
      intro s f g
      induction s using Multiset.induction with
      | empty => simp
      | cons x xs ihx => simp only [Multiset.map_cons, Multiset.sum_cons, ihx]; ring
    have hbind_sum : (t.deleteLeaves.bind children).count R =
        ((children t).map fun c =>
          ((if c = CTree.leaf then {mkNode ((children t).erase c)}
            else c.deleteLeaves.map fun c' => mkNode (c' ::ₘ (children t).erase c)).bind children).count R).sum := by
      rw [deleteLeaves_eq_bind, Multiset.bind_assoc]
      have hcnt_bind : ∀ (M : Multiset CTree) (F : CTree → Multiset CTree),
          (M.bind F).count R = (M.map fun c => (F c).count R).sum := by
        intro M F
        induction M using Multiset.induction with
        | empty => simp
        | cons x xs ihx => simp [Multiset.cons_bind, Multiset.count_add, ihx]
      exact hcnt_bind (children t) _
    have hlhs : ((children t).map fun c =>
        ((if c = CTree.leaf then {mkNode ((children t).erase c)}
          else c.deleteLeaves.map fun c' => mkNode (c' ::ₘ (children t).erase c)).bind children).count R +
        (if c = R then L c else 0)).sum =
        (t.deleteLeaves.bind children).count R + L R * (children t).count R := by
      rw [hsum_add, ← hbind_sum]
      congr 1
      have h1 : ∀ M : Multiset CTree,
          (M.map fun c => if c = R then L c else 0).sum = L R * M.count R := by
        intro M
        induction M using Multiset.induction with
        | empty => simp
        | cons x xs ihx =>
          simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.count_cons, ihx]
          by_cases hxr : x = R
          · subst hxr; simp; ring
          · simp [hxr, Ne.symm hxr]
      exact h1 (children t)
    have hrhs : ((children t).map fun c =>
        L c * (children t).count R +
        (if c.size = R.size + 1 then c.deleteLeaves.count R else 0)).sum =
        t.deleteLeaves.card * (children t).count R +
        (((children t).filter (fun c => c.size = R.size + 1)).map
          (fun c => c.deleteLeaves.count R)).sum := by
      rw [hsum_add]
      congr 1
      · rw [hcard_eq t]
        have h1 : ∀ (M : Multiset CTree) (k : ℕ),
            (M.map fun c => L c * k).sum = (M.map L).sum * k := by
          intro M k
          induction M using Multiset.induction with
          | empty => simp
          | cons x xs ihx => simp [ihx, Nat.add_mul]
        exact h1 (children t) ((children t).count R)
      · have h1 : ∀ M : Multiset CTree,
            (M.map fun c => if c.size = R.size + 1 then c.deleteLeaves.count R else 0).sum =
            ((M.filter fun c => c.size = R.size + 1).map fun c => c.deleteLeaves.count R).sum := by
          intro M
          induction M using Multiset.induction with
          | empty => simp
          | cons x xs ihx =>
            simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.filter_cons, ihx]
            split_ifs <;> simp
        exact h1 (children t)
    rw [← hlhs, ← hrhs]
    exact hsum_step (children t) _ _ hstep
  have hcount_all : ∀ k : ℕ, ∀ R : CTree,
      max t₁.size t₂.size - k ≤ R.size →
      (children t₁).count R = (children t₂).count R := by
    intro k
    induction k with
    | zero =>
      intro R hR
      have h1 : R ∉ children t₁ := fun hm => by
        have := size_child_lt hm; omega
      have h2 : R ∉ children t₂ := fun hm => by
        have := size_child_lt hm; omega
      rw [Multiset.count_eq_zero.mpr h1, Multiset.count_eq_zero.mpr h2]
    | succ k ih =>
      intro R hR
      have hfilt : (children t₁).filter (fun c => c.size = R.size + 1) =
          (children t₂).filter (fun c => c.size = R.size + 1) := by
        ext c
        rw [Multiset.count_filter, Multiset.count_filter]
        split_ifs with hcs
        · exact ih c (by omega)
        · rfl
      have hf1 := hcount_formula t₁ h₁ R
      have hf2 := hcount_formula t₂ h₂ R
      rw [hdel, hfilt] at hf1
      have hD_eq : t₁.deleteLeaves.card = t₂.deleteLeaves.card := by rw [hdel]
      by_cases h0 : (children t₁).count R = 0 ∧ (children t₂).count R = 0
      · exact h0.1.trans h0.2.symm
      · have hLR_lt : L R < t₂.deleteLeaves.card := by
          have hmem_either : R ∈ children t₁ ∨ R ∈ children t₂ := by
            by_contra hnone
            push Not at hnone
            exact h0 ⟨Multiset.count_eq_zero.mpr hnone.1, Multiset.count_eq_zero.mpr hnone.2⟩
          have hlt_of_mem : ∀ (t : CTree), 2 ≤ t.rootDeg → R ∈ children t →
              L R < t.deleteLeaves.card := by
            intro t hdt hRt
            rw [hcard_eq t]
            have hcons := (Multiset.cons_erase hRt).symm
            have her_pos : 0 < ((children t).erase R).card := by
              rw [Multiset.card_erase_of_mem hRt]
              change 0 < t.rootDeg - 1
              omega
            obtain ⟨b, hb⟩ := Multiset.card_pos_iff_exists_mem.mp her_pos
            have hcons2 := (Multiset.cons_erase hb).symm
            rw [hcons, hcons2]
            simp only [Multiset.map_cons, Multiset.sum_cons]
            have := hL_pos b
            omega
          rcases hmem_either with h1' | h2'
          · rw [← hD_eq]; exact hlt_of_mem t₁ hd₁ h1'
          · exact hlt_of_mem t₂ hd₂ h2'
        have hmul_eq : (t₂.deleteLeaves.card - L R) * (children t₁).count R =
            (t₂.deleteLeaves.card - L R) * (children t₂).count R := by
          have h1' : t₂.deleteLeaves.card * (children t₁).count R + L R * (children t₂).count R =
              t₂.deleteLeaves.card * (children t₂).count R + L R * (children t₁).count R := by
            omega
          have hsub : ∀ a b c : ℕ, b ≤ a → (a - b) * c + b * c = a * c := by
            intro a b c hba; rw [← Nat.add_mul, Nat.sub_add_cancel hba]
          have ha1 := hsub t₂.deleteLeaves.card (L R) ((children t₁).count R) (Nat.le_of_lt hLR_lt)
          have ha2 := hsub t₂.deleteLeaves.card (L R) ((children t₂).count R) (Nat.le_of_lt hLR_lt)
          omega
        exact Nat.eq_of_mul_eq_mul_left (by omega) hmul_eq
  have hch : children t₁ = children t₂ := by
    ext R
    exact hcount_all (max t₁.size t₂.size) R (by omega)
  rw [← mkNode_children h₁, ← mkNode_children h₂, hch]

inductive CenSig : Type
  | uni (t : CTree) : CenSig
  | bi (p : Multiset CTree) : CenSig

def biDeck (A B : CTree) : Multiset CenSig :=
  A.deleteLeaves.map (fun A' => CenSig.uni (mkNode (A' ::ₘ children B))) +
  B.deleteLeaves.map (fun B' => CenSig.uni (mkNode (B' ::ₘ children A)))

def uniCard (n : ℕ) (t' : CTree) : CenSig :=
  match ((children t').filter (fun a => 2 * a.size = n - 1)).sort (· ≤ ·) with
  | a :: _ => CenSig.bi (mpair a (mkNode ((children t').erase a)))
  | [] => CenSig.uni t'

def uniDeck (n : ℕ) (t : CTree) : Multiset CenSig :=
  t.deleteLeaves.map (uniCard n)

lemma uniCard_of_all_lt {n : ℕ} {t' : CTree}
    (h : ∀ a ∈ children t', 2 * a.size < n - 1) :
    uniCard n t' = CenSig.uni t' := by
  unfold uniCard
  have hemp : (children t').filter (fun a => 2 * a.size = n - 1) = 0 := by
    rw [Multiset.eq_zero_iff_forall_notMem]
    intro a ha
    rw [Multiset.mem_filter] at ha
    have := h a ha.1
    omega
  rw [hemp]
  simp

lemma uniCard_of_unique_big {n : ℕ} {t' a : CTree}
    (ha : a ∈ children t') (hsz : 2 * a.size = n - 1)
    (hother : ∀ b ∈ (children t').erase a, 2 * b.size < n - 1) :
    uniCard n t' = CenSig.bi (mpair a (mkNode ((children t').erase a))) := by
  unfold uniCard
  have hfilt : (children t').filter (fun x => 2 * x.size = n - 1) = {a} := by
    rw [← Multiset.cons_erase ha, Multiset.filter_cons, if_pos hsz]
    have h0 : ((children t').erase a).filter (fun x => 2 * x.size = n - 1) = 0 := by
      rw [Multiset.eq_zero_iff_forall_notMem]
      intro x hx
      rw [Multiset.mem_filter] at hx
      have := hother x hx.1
      omega
    rw [h0]; rfl
  rw [hfilt]
  simp

private lemma single_of_pair_cancel {A₁ A₂ : CTree} {M : Multiset CTree}
    (hM : 0 < M.card)
    (h : M.map (fun x => mpair A₁ x) = M.map (fun x => mpair A₂ x)) :
    A₁ = A₂ := by
  have hbind := congrArg (fun P : Multiset (Multiset CTree) => P.bind id) h
  have hflat : ∀ (N : Multiset CTree) (A : CTree),
      (N.map (fun x => mpair A x)).bind id = Multiset.replicate N.card A + N := by
    intro N A
    induction N using Multiset.induction with
    | empty => simp
    | cons x xs ihx =>
      rw [Multiset.map_cons, Multiset.cons_bind, id_eq, ihx, Multiset.card_cons,
        Multiset.replicate_succ, mpair]
      simp only [Multiset.cons_add, Multiset.zero_add]
      rw [Multiset.add_cons, Multiset.cons_swap]
  rw [hflat M A₁, hflat M A₂] at hbind
  have hrep := add_right_cancel hbind
  have hmem : A₁ ∈ Multiset.replicate M.card A₂ := by
    rw [← hrep]
    exact Multiset.mem_replicate.mpr ⟨Nat.ne_of_gt hM, rfl⟩
  exact (Multiset.mem_replicate.mp hmem).2

/-- Pure `CTree` reconstruction for all bicentroidal trees (`k ≥ 3`, not paths). -/
lemma bi_reconstruct {k : ℕ} (hk : 3 ≤ k)
    {A₁ B₁ A₂ B₂ : CTree}
    (hA₁ : A₁.IsCanon) (hB₁ : B₁.IsCanon) (hA₂ : A₂.IsCanon) (hB₂ : B₂.IsCanon)
    (hsA₁ : A₁.size = k) (hsB₁ : B₁.size = k) (hsA₂ : A₂.size = k) (hsB₂ : B₂.size = k)
    (hnp₁ : ¬ (A₁.IsPath ∧ B₁.IsPath)) (hnp₂ : ¬ (A₂.IsPath ∧ B₂.IsPath))
    (hdeck : biDeck A₁ B₁ = biDeck A₂ B₂) :
    mpair A₁ B₁ = mpair A₂ B₂ := by
  -- Extract the underlying `Multiset CTree` of unicentroidal cards
  let unUni : CenSig → CTree := fun s => match s with | .uni t => t | .bi _ => CTree.leaf
  have hun : ∀ A B : CTree, (biDeck A B).map unUni =
      A.deleteLeaves.map (fun A' => mkNode (A' ::ₘ children B)) +
      B.deleteLeaves.map (fun B' => mkNode (B' ::ₘ children A)) := by
    intro A B; unfold biDeck; simp [unUni]
  have hcards : A₁.deleteLeaves.map (fun A' => mkNode (A' ::ₘ children B₁)) +
      B₁.deleteLeaves.map (fun B' => mkNode (B' ::ₘ children A₁)) =
      A₂.deleteLeaves.map (fun A' => mkNode (A' ::ₘ children B₂)) +
      B₂.deleteLeaves.map (fun B' => mkNode (B' ::ₘ children A₂)) := by
    rw [← hun A₁ B₁, ← hun A₂ B₂, hdeck]
  have hpos_del : ∀ {X : CTree}, X.size = k → 0 < X.deleteLeaves.card := fun hX =>
    deleteLeaves_card_pos (by omega)
  have hdeg_pos : ∀ {X : CTree}, X.size = k → 1 ≤ X.rootDeg := by
    intro X hX
    rw [CTree.rootDeg]
    by_contra h0
    have h0' : (children X).card = 0 := by omega
    have hemp : children X = 0 := Multiset.card_eq_zero.mp h0'
    rw [size_eq_children, hemp] at hX
    simp at hX; omega
  -- Helper: recover `Y` from `mkNode (X' ::ₘ children Y)` when `2 ≤ Y.rootDeg`!
  let stripBig : CTree → CTree := fun t =>
    mkNode ((children t).filter (fun b => b.size ≠ k - 1))
  have hstrip : ∀ {X Y X' : CTree}, X.IsCanon → Y.IsCanon → X.size = k → Y.size = k →
      2 ≤ Y.rootDeg → X' ∈ X.deleteLeaves →
      stripBig (mkNode (X' ::ₘ children Y)) = Y := by
    intro X Y X' hX hY hsX hsY hdY hX'
    have hsX' : X'.size = k - 1 := by
      have := (mem_deleteLeaves_props hX hX').2.1; omega
    have hY_lt : ∀ b ∈ children Y, b.size ≠ k - 1 := by
      intro b hb hbe
      have hcons := (Multiset.cons_erase hb).symm
      have her_pos : 0 < ((children Y).erase b).card := by
        rw [Multiset.card_erase_of_mem hb]
        change 0 < Y.rootDeg - 1; omega
      obtain ⟨c, hc⟩ := Multiset.card_pos_iff_exists_mem.mp her_pos
      have hcons2 := (Multiset.cons_erase hc).symm
      rw [size_eq_children Y, hcons, hcons2] at hsY
      simp only [Multiset.map_cons, Multiset.sum_cons] at hsY
      have := size_pos c
      omega
    dsimp [stripBig]
    rw [children_mkNode, Multiset.filter_cons, if_neg (by omega : ¬ X'.size ≠ k - 1), zero_add]
    rw [Multiset.filter_eq_self.mpr hY_lt]
    exact mkNode_children hY
  have hdeg_card : ∀ (X Y : CTree) (X' : CTree), (mkNode (X' ::ₘ children Y)).rootDeg = Y.rootDeg + 1 := by
    intro X Y X'; simp [CTree.rootDeg]
  -- Split on whether `deg ≥ 3` cards exist and whether `deg = 2` cards exist
  have hcards_deg3 := congrArg (fun M : Multiset CTree => M.filter (fun t => 3 ≤ t.rootDeg)) hcards
  have hcards_deg2 := congrArg (fun M : Multiset CTree => M.filter (fun t => t.rootDeg = 2)) hcards
  have hfilt3 : ∀ {X Y : CTree}, X.size = k → Y.size = k →
      (X.deleteLeaves.map (fun X' => mkNode (X' ::ₘ children Y)) +
       Y.deleteLeaves.map (fun Y' => mkNode (Y' ::ₘ children X))).filter (fun t => 3 ≤ t.rootDeg) =
      (if 2 ≤ Y.rootDeg then X.deleteLeaves.map (fun X' => mkNode (X' ::ₘ children Y)) else 0) +
      (if 2 ≤ X.rootDeg then Y.deleteLeaves.map (fun Y' => mkNode (Y' ::ₘ children X)) else 0) := by
    intro X Y hsX hsY
    rw [Multiset.filter_add]
    congr 1
    · split_ifs with hY
      · rw [Multiset.filter_eq_self]; intro t ht
        obtain ⟨X', _, rfl⟩ := Multiset.mem_map.mp ht
        rw [hdeg_card X Y X']; omega
      · rw [Multiset.eq_zero_iff_forall_notMem]; intro t ht
        rw [Multiset.mem_filter] at ht
        obtain ⟨X', _, rfl⟩ := Multiset.mem_map.mp ht.1
        rw [hdeg_card X Y X'] at ht; omega
    · split_ifs with hX
      · rw [Multiset.filter_eq_self]; intro t ht
        obtain ⟨Y', _, rfl⟩ := Multiset.mem_map.mp ht
        rw [hdeg_card Y X Y']; omega
      · rw [Multiset.eq_zero_iff_forall_notMem]; intro t ht
        rw [Multiset.mem_filter] at ht
        obtain ⟨Y', _, rfl⟩ := Multiset.mem_map.mp ht.1
        rw [hdeg_card Y X Y'] at ht; omega
  have hfilt2 : ∀ {X Y : CTree}, X.size = k → Y.size = k →
      (X.deleteLeaves.map (fun X' => mkNode (X' ::ₘ children Y)) +
       Y.deleteLeaves.map (fun Y' => mkNode (Y' ::ₘ children X))).filter (fun t => t.rootDeg = 2) =
      (if Y.rootDeg = 1 then X.deleteLeaves.map (fun X' => mkNode (X' ::ₘ children Y)) else 0) +
      (if X.rootDeg = 1 then Y.deleteLeaves.map (fun Y' => mkNode (Y' ::ₘ children X)) else 0) := by
    intro X Y hsX hsY
    rw [Multiset.filter_add]
    congr 1
    · split_ifs with hY
      · rw [Multiset.filter_eq_self]; intro t ht
        obtain ⟨X', _, rfl⟩ := Multiset.mem_map.mp ht
        rw [hdeg_card X Y X']; omega
      · rw [Multiset.eq_zero_iff_forall_notMem]; intro t ht
        rw [Multiset.mem_filter] at ht
        obtain ⟨X', _, rfl⟩ := Multiset.mem_map.mp ht.1
        rw [hdeg_card X Y X'] at ht; omega
    · split_ifs with hX
      · rw [Multiset.filter_eq_self]; intro t ht
        obtain ⟨Y', _, rfl⟩ := Multiset.mem_map.mp ht
        rw [hdeg_card Y X Y']; omega
      · rw [Multiset.eq_zero_iff_forall_notMem]; intro t ht
        rw [Multiset.mem_filter] at ht
        obtain ⟨Y', _, rfl⟩ := Multiset.mem_map.mp ht.1
        rw [hdeg_card Y X Y'] at ht; omega
  rw [hfilt3 hsA₁ hsB₁, hfilt3 hsA₂ hsB₂] at hcards_deg3
  rw [hfilt2 hsA₁ hsB₁, hfilt2 hsA₂ hsB₂] at hcards_deg2
  have h1a := hdeg_pos hsA₁; have h1b := hdeg_pos hsB₁
  have h2a := hdeg_pos hsA₂; have h2b := hdeg_pos hsB₂
  -- Helper for Subcase 1b (one side has rootDeg ≥ 2, the other has rootDeg = 1)
  have sub1b : ∀ {X₁ Y₁ X₂ Y₂ : CTree},
      X₁.IsCanon → Y₁.IsCanon → X₂.IsCanon → Y₂.IsCanon →
      X₁.size = k → Y₁.size = k → X₂.size = k → Y₂.size = k →
      2 ≤ X₁.rootDeg → Y₁.rootDeg = 1 → 2 ≤ X₂.rootDeg → Y₂.rootDeg = 1 →
      Y₁.deleteLeaves.map (fun Y' => mkNode (Y' ::ₘ children X₁)) =
        Y₂.deleteLeaves.map (fun Y' => mkNode (Y' ::ₘ children X₂)) →
      X₁.deleteLeaves.map (fun X' => mkNode (X' ::ₘ children Y₁)) =
        X₂.deleteLeaves.map (fun X' => mkNode (X' ::ₘ children Y₂)) →
      X₁ = X₂ ∧ Y₁ = Y₂ := by
    intro X₁ Y₁ X₂ Y₂ hX₁ hY₁ hX₂ hY₂ hsX₁ hsY₁ hsX₂ hsY₂ hdX₁ hdY₁ hdX₂ hdY₂ h3 h2
    obtain ⟨Y'₁, hY'₁⟩ := Multiset.card_pos_iff_exists_mem.mp (hpos_del hsY₁)
    have hmem : mkNode (Y'₁ ::ₘ children X₁) ∈
        Y₂.deleteLeaves.map (fun Y' => mkNode (Y' ::ₘ children X₂)) := by
      rw [← h3]; exact Multiset.mem_map_of_mem _ hY'₁
    obtain ⟨Y'₂, hY'₂, heq⟩ := Multiset.mem_map.mp hmem
    have hXeq : X₁ = X₂ := by
      have s1 := hstrip hY₁ hX₁ hsY₁ hsX₁ hdX₁ hY'₁
      have s2 := hstrip hY₂ hX₂ hsY₂ hsX₂ hdX₂ hY'₂
      rw [← s1, ← s2, heq]
    subst hXeq
    obtain ⟨y₁, hy₁⟩ := Multiset.card_eq_one.mp hdY₁
    obtain ⟨y₂, hy₂⟩ := Multiset.card_eq_one.mp hdY₂
    have hpair_eq : X₁.deleteLeaves.map (fun X' => mpair y₁ X') =
        X₁.deleteLeaves.map (fun X' => mpair y₂ X') := by
      have hch := congrArg (fun M : Multiset CTree => M.map children) h2
      simp only [Multiset.map_map, Function.comp_def, children_mkNode, hy₁, hy₂] at hch
      have hswap : ∀ y : CTree,
          X₁.deleteLeaves.map (fun X' => X' ::ₘ ({y} : Multiset CTree)) =
          X₁.deleteLeaves.map (fun X' => mpair y X') := by
        intro y
        apply Multiset.map_congr rfl
        intro X' _
        exact Multiset.cons_swap X' y 0
      rwa [hswap y₁, hswap y₂] at hch
    have hyeq := single_of_pair_cancel (hpos_del hsX₁) hpair_eq
    have hYeq : Y₁ = Y₂ := by
      rw [← mkNode_children hY₁, ← mkNode_children hY₂, hy₁, hy₂, hyeq]
    exact ⟨rfl, hYeq⟩
  -- Now split cleanly on root degrees of A₁, B₁, A₂, B₂!
  by_cases hA1_2 : 2 ≤ A₁.rootDeg <;> by_cases hB1_2 : 2 ≤ B₁.rootDeg
  · -- Subcase 1a: both A₁, B₁ have rootDeg ≥ 2, so hcards_deg2 = 0 → both A₂, B₂ have rootDeg ≥ 2!
    have h2_0 : (if B₂.rootDeg = 1 then A₂.deleteLeaves.map (fun A' => mkNode (A' ::ₘ children B₂)) else 0) +
        (if A₂.rootDeg = 1 then B₂.deleteLeaves.map (fun B' => mkNode (B' ::ₘ children A₂)) else 0) = 0 := by
      rw [← hcards_deg2, if_neg (by omega), if_neg (by omega), add_zero]
    have hA2_2 : 2 ≤ A₂.rootDeg := by
      by_contra hlt
      have h1 : A₂.rootDeg = 1 := by omega
      rw [if_pos h1] at h2_0
      have hc := congrArg Multiset.card h2_0
      simp only [Multiset.card_add, Multiset.card_map, Multiset.card_zero] at hc
      have := hpos_del hsB₂; omega
    have hB2_2 : 2 ≤ B₂.rootDeg := by
      by_contra hlt
      have h1 : B₂.rootDeg = 1 := by omega
      rw [if_pos h1] at h2_0
      have hc := congrArg Multiset.card h2_0
      simp only [Multiset.card_add, Multiset.card_map, Multiset.card_zero] at hc
      have := hpos_del hsA₂; omega
    have hset : ∀ {X Y : CTree}, X.IsCanon → Y.IsCanon → X.size = k → Y.size = k →
        2 ≤ X.rootDeg → 2 ≤ Y.rootDeg → ∀ t : CTree,
        t ∈ (X.deleteLeaves.map (fun X' => mkNode (X' ::ₘ children Y)) +
          Y.deleteLeaves.map (fun Y' => mkNode (Y' ::ₘ children X))).map stripBig ↔
        t = X ∨ t = Y := by
      intro X Y hX hY hsX hsY hdX hdY t
      simp only [Multiset.map_add, Multiset.mem_add, Multiset.mem_map]
      constructor
      · rintro (⟨c, ⟨X', hX', rfl⟩, rfl⟩ | ⟨c, ⟨Y', hY', rfl⟩, rfl⟩)
        · exact Or.inr (hstrip hX hY hsX hsY hdY hX')
        · exact Or.inl (hstrip hY hX hsY hsX hdX hY')
      · rintro (ht | ht)
        · rw [ht]
          obtain ⟨Y', hY'⟩ := Multiset.card_pos_iff_exists_mem.mp (hpos_del hsY)
          exact Or.inr ⟨mkNode (Y' ::ₘ children X), ⟨Y', hY', rfl⟩, hstrip hY hX hsY hsX hdX hY'⟩
        · rw [ht]
          obtain ⟨X', hX'⟩ := Multiset.card_pos_iff_exists_mem.mp (hpos_del hsX)
          exact Or.inl ⟨mkNode (X' ::ₘ children Y), ⟨X', hX', rfl⟩, hstrip hX hY hsX hsY hdY hX'⟩
    have hiff : ∀ t : CTree, (t = A₁ ∨ t = B₁) ↔ (t = A₂ ∨ t = B₂) := by
      intro t
      rw [← hset hA₁ hB₁ hsA₁ hsB₁ hA1_2 hB1_2 t, ← hset hA₂ hB₂ hsA₂ hsB₂ hA2_2 hB2_2 t, hcards]
    rcases (hiff A₁).mp (Or.inl rfl) with rfl | rfl
    · rcases (hiff B₁).mp (Or.inr rfl) with rfl | rfl
      · rcases (hiff B₂).mpr (Or.inr rfl) with rfl | rfl <;> rfl
      · rfl
    · rcases (hiff B₁).mp (Or.inr rfl) with rfl | rfl
      · exact mpair_comm _ _
      · rcases (hiff A₂).mpr (Or.inl rfl) with rfl | rfl <;> rfl
  · -- A₁.rootDeg ≥ 2, B₁.rootDeg = 1 → Subcase 1b!
    have hB1_1 : B₁.rootDeg = 1 := by omega
    rw [if_neg hB1_2, if_pos hA1_2, zero_add] at hcards_deg3
    rw [if_pos hB1_1, if_neg (by omega : A₁.rootDeg ≠ 1), add_zero] at hcards_deg2
    by_cases hA2_2 : 2 ≤ A₂.rootDeg <;> by_cases hB2_2 : 2 ≤ B₂.rootDeg
    · rw [if_neg (by omega : B₂.rootDeg ≠ 1), if_neg (by omega : A₂.rootDeg ≠ 1), add_zero] at hcards_deg2
      have hc := congrArg Multiset.card hcards_deg2
      simp only [Multiset.card_map, Multiset.card_zero] at hc
      have := hpos_del hsA₁; omega
    · have hB2_1 : B₂.rootDeg = 1 := by omega
      rw [if_neg hB2_2, if_pos hA2_2, zero_add] at hcards_deg3
      rw [if_pos hB2_1, if_neg (by omega : A₂.rootDeg ≠ 1), add_zero] at hcards_deg2
      obtain ⟨hA, hB⟩ := sub1b hA₁ hB₁ hA₂ hB₂ hsA₁ hsB₁ hsA₂ hsB₂ hA1_2 hB1_1 hA2_2 hB2_1
        hcards_deg3 hcards_deg2
      rw [hA, hB]
    · have hA2_1 : A₂.rootDeg = 1 := by omega
      rw [if_pos hB2_2, if_neg hA2_2, add_zero] at hcards_deg3
      rw [if_neg (by omega : B₂.rootDeg ≠ 1), if_pos hA2_1, zero_add] at hcards_deg2
      obtain ⟨hA, hB⟩ := sub1b hA₁ hB₁ hB₂ hA₂ hsA₁ hsB₁ hsB₂ hsA₂ hA1_2 hB1_1 hB2_2 hA2_1
        hcards_deg3 hcards_deg2
      rw [hA, hB, mpair_comm]
    · rw [if_neg hB2_2, if_neg hA2_2, add_zero] at hcards_deg3
      have hc := congrArg Multiset.card hcards_deg3
      simp only [Multiset.card_map, Multiset.card_zero] at hc
      have := hpos_del hsB₁; omega
  · -- A₁.rootDeg = 1, B₁.rootDeg ≥ 2 → Subcase 1b (symmetric)!
    have hA1_1 : A₁.rootDeg = 1 := by omega
    rw [if_pos hB1_2, if_neg hA1_2, add_zero] at hcards_deg3
    rw [if_neg (by omega : B₁.rootDeg ≠ 1), if_pos hA1_1, zero_add] at hcards_deg2
    by_cases hA2_2 : 2 ≤ A₂.rootDeg <;> by_cases hB2_2 : 2 ≤ B₂.rootDeg
    · rw [if_neg (by omega : B₂.rootDeg ≠ 1), if_neg (by omega : A₂.rootDeg ≠ 1), add_zero] at hcards_deg2
      have hc := congrArg Multiset.card hcards_deg2
      simp only [Multiset.card_map, Multiset.card_zero] at hc
      have := hpos_del hsB₁; omega
    · have hB2_1 : B₂.rootDeg = 1 := by omega
      rw [if_neg hB2_2, if_pos hA2_2, zero_add] at hcards_deg3
      rw [if_pos hB2_1, if_neg (by omega : A₂.rootDeg ≠ 1), add_zero] at hcards_deg2
      obtain ⟨hB, hA⟩ := sub1b hB₁ hA₁ hA₂ hB₂ hsB₁ hsA₁ hsA₂ hsB₂ hB1_2 hA1_1 hA2_2 hB2_1
        hcards_deg3 hcards_deg2
      rw [hA, hB, mpair_comm]
    · have hA2_1 : A₂.rootDeg = 1 := by omega
      rw [if_pos hB2_2, if_neg hA2_2, add_zero] at hcards_deg3
      rw [if_neg (by omega : B₂.rootDeg ≠ 1), if_pos hA2_1, zero_add] at hcards_deg2
      obtain ⟨hB, hA⟩ := sub1b hB₁ hA₁ hB₂ hA₂ hsB₁ hsA₁ hsB₂ hsA₂ hB1_2 hA1_1 hB2_2 hA2_1
        hcards_deg3 hcards_deg2
      rw [hA, hB]
    · rw [if_neg hB2_2, if_neg hA2_2, add_zero] at hcards_deg3
      have hc := congrArg Multiset.card hcards_deg3
      simp only [Multiset.card_map, Multiset.card_zero] at hc
      have := hpos_del hsA₁; omega
  · -- Subcase 1c: both A₁, B₁ have rootDeg = 1 → hcards_deg3 = 0 → both A₂, B₂ have rootDeg = 1!
    have hA1_1 : A₁.rootDeg = 1 := by omega
    have hB1_1 : B₁.rootDeg = 1 := by omega
    rw [if_neg hB1_2, if_neg hA1_2, add_zero] at hcards_deg3
    have hA2_1 : A₂.rootDeg = 1 := by
      by_contra hne
      have hge : 2 ≤ A₂.rootDeg := by omega
      rw [if_pos hge] at hcards_deg3
      have hc := congrArg Multiset.card hcards_deg3.symm
      simp only [Multiset.card_add, Multiset.card_map, Multiset.card_zero] at hc
      have := hpos_del hsB₂; omega
    have hB2_1 : B₂.rootDeg = 1 := by
      by_contra hne
      have hge : 2 ≤ B₂.rootDeg := by omega
      rw [if_pos hge] at hcards_deg3
      have hc := congrArg Multiset.card hcards_deg3.symm
      simp only [Multiset.card_add, Multiset.card_map, Multiset.card_zero] at hc
      have := hpos_del hsA₂; omega
    obtain ⟨a₁, ha₁⟩ := Multiset.card_eq_one.mp hA1_1
    obtain ⟨b₁, hb₁⟩ := Multiset.card_eq_one.mp hB1_1
    obtain ⟨a₂, ha₂⟩ := Multiset.card_eq_one.mp hA2_1
    obtain ⟨b₂, hb₂⟩ := Multiset.card_eq_one.mp hB2_1
    have hA1_eq : A₁ = CTree.plus a₁ := by rw [← mkNode_children hA₁, ha₁]; rfl
    have hB1_eq : B₁ = CTree.plus b₁ := by rw [← mkNode_children hB₁, hb₁]; rfl
    have hA2_eq : A₂ = CTree.plus a₂ := by rw [← mkNode_children hA₂, ha₂]; rfl
    have hB2_eq : B₂ = CTree.plus b₂ := by rw [← mkNode_children hB₂, hb₂]; rfl
    have ha1_can : a₁.IsCanon := isCanon_child hA₁ (by rw [ha₁]; simp)
    have hb1_can : b₁.IsCanon := isCanon_child hB₁ (by rw [hb₁]; simp)
    have ha2_can : a₂.IsCanon := isCanon_child hA₂ (by rw [ha₂]; simp)
    have hb2_can : b₂.IsCanon := isCanon_child hB₂ (by rw [hb₂]; simp)
    have ha1_sz : a₁.size = k - 1 := by rw [hA1_eq, size_plus] at hsA₁; omega
    have hb1_sz : b₁.size = k - 1 := by rw [hB1_eq, size_plus] at hsB₁; omega
    have ha2_sz : a₂.size = k - 1 := by rw [hA2_eq, size_plus] at hsA₂; omega
    have hb2_sz : b₂.size = k - 1 := by rw [hB2_eq, size_plus] at hsB₂; omega
    have hnp1' : ¬ (a₁.IsPath ∧ b₁.IsPath) := by
      rw [hA1_eq, hB1_eq, isPath_plus_iff, isPath_plus_iff] at hnp₁; exact hnp₁
    have hnp2' : ¬ (a₂.IsPath ∧ b₂.IsPath) := by
      rw [hA2_eq, hB2_eq, isPath_plus_iff, isPath_plus_iff] at hnp₂; exact hnp₂
    have hpd : pairDeck a₁ b₁ = pairDeck a₂ b₂ := by
      have hch := congrArg (fun M : Multiset CTree => M.map children) hcards
      have hrewrite : ∀ {X Y x y : CTree}, X = CTree.plus x → Y = CTree.plus y →
          2 ≤ x.size → 2 ≤ y.size →
          (X.deleteLeaves.map (fun X' => mkNode (X' ::ₘ children Y)) +
           Y.deleteLeaves.map (fun Y' => mkNode (Y' ::ₘ children X))).map children =
          pairDeck x y := by
        intro X Y x y hX hY hsx hsy
        subst hX hY
        rw [deleteLeaves_plus hsx, deleteLeaves_plus hsy]
        simp only [Multiset.map_add, Multiset.map_map, Function.comp_def, children_mkNode]
        unfold pairDeck
        congr 1
        · apply Multiset.map_congr rfl; intro t _
          have hcy : children (CTree.plus y) = {y} := children_mkNode {y}
          rw [hcy]
          change CTree.plus t ::ₘ ({y} : Multiset CTree) = mpair y (CTree.plus t)
          exact Multiset.cons_swap (CTree.plus t) y 0
        · apply Multiset.map_congr rfl; intro t _
          have hcx : children (CTree.plus x) = {x} := children_mkNode {x}
          rw [hcx]
          change CTree.plus t ::ₘ ({x} : Multiset CTree) = mpair x (CTree.plus t)
          exact Multiset.cons_swap (CTree.plus t) x 0
      rw [hrewrite hA1_eq hB1_eq (by omega) (by omega),
          hrewrite hA2_eq hB2_eq (by omega) (by omega)] at hch
      exact hch
    have hpair := pairDeck_reconstruct (m := k - 1) (by omega)
      ha1_can hb1_can ha2_can hb2_can ha1_sz hb1_sz ha2_sz hb2_sz hnp1' hnp2' hpd
    have hmap := congrArg (Multiset.map CTree.plus) hpair
    simp only [mpair, Multiset.map_cons, Multiset.map_zero] at hmap
    rw [hA1_eq, hB1_eq, hA2_eq, hB2_eq]
    exact hmap

/-- Pure `CTree` reconstruction for all unicentroidal trees (`n ≥ 5`, not paths). -/
lemma uni_reconstruct {n : ℕ} (hn : 5 ≤ n)
    {t₁ t₂ : CTree}
    (h₁ : t₁.IsCanon) (h₂ : t₂.IsCanon)
    (hs₁ : t₁.size = n) (hs₂ : t₂.size = n)
    (hcen₁ : ∀ b ∈ children t₁, 2 * b.size < n)
    (hcen₂ : ∀ b ∈ children t₂, 2 * b.size < n)
    (hbsz : (children t₁).map CTree.size = (children t₂).map CTree.size)
    (hnp₁ : ¬ (t₁.rootDeg = 2 ∧ ∀ b ∈ children t₁, b.IsPath))
    (hnp₂ : ¬ (t₂.rootDeg = 2 ∧ ∀ b ∈ children t₂, b.IsPath))
    (hdeck : uniDeck n t₁ = uniDeck n t₂) :
    t₁ = t₂ := by
  classical
  have hd_ge2 : ∀ {t : CTree}, t.size = n → (∀ b ∈ children t, 2 * b.size < n) → 2 ≤ t.rootDeg := by
    intro t hst hcent
    rw [CTree.rootDeg]
    by_contra hlt
    have hle1 : (children t).card ≤ 1 := by omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1'
    · have hemp := Multiset.card_eq_zero.mp h0
      rw [size_eq_children, hemp] at hst; simp at hst; omega
    · obtain ⟨b, hb⟩ := Multiset.card_eq_one.mp h1'
      have hbm : b ∈ children t := by rw [hb]; simp
      have hcb := hcent b hbm
      rw [size_eq_children, hb] at hst; simp at hst; omega
  have hd₁ : 2 ≤ t₁.rootDeg := hd_ge2 hs₁ hcen₁
  have hd₂ : 2 ≤ t₂.rootDeg := hd_ge2 hs₂ hcen₂
  -- Case split on whether there is a branch `b` with `2 * b.size = n - 1`!
  by_cases hbig : ∃ b ∈ children t₁, 2 * b.size = n - 1
  · -- Subcase 2b or 2c: `n = 2m + 1` is odd, `m = (n - 1) / 2 ≥ 2`!
    obtain ⟨A₁, hA₁_mem, hA₁_2⟩ := hbig
    let m := A₁.size
    have hm_ge2 : 2 ≤ m := by omega
    have hn_eq : n = 2 * m + 1 := by omega
    have hA₂_ex : ∃ A₂ ∈ children t₂, A₂.size = m := by
      have hmem : m ∈ (children t₁).map CTree.size := Multiset.mem_map_of_mem _ hA₁_mem
      rw [hbsz] at hmem
      exact Multiset.mem_map.mp hmem
    obtain ⟨A₂, hA₂_mem, hA₂_sz⟩ := hA₂_ex
    let rem₁ := (children t₁).erase A₁
    let rem₂ := (children t₂).erase A₂
    have hch₁ : children t₁ = A₁ ::ₘ rem₁ := (Multiset.cons_erase hA₁_mem).symm
    have hch₂ : children t₂ = A₂ ::ₘ rem₂ := (Multiset.cons_erase hA₂_mem).symm
    have hrem_sz_eq : rem₁.map CTree.size = rem₂.map CTree.size := by
      have h := hbsz
      rw [hch₁, hch₂, Multiset.map_cons, Multiset.map_cons, hA₂_sz] at h
      exact (Multiset.cons_inj_right m).mp h
    have hrem₁_sum : (rem₁.map CTree.size).sum = m := by
      rw [size_eq_children, hch₁, Multiset.map_cons, Multiset.sum_cons] at hs₁; omega
    have hrem₂_sum : (rem₂.map CTree.size).sum = m := by
      rw [size_eq_children, hch₂, Multiset.map_cons, Multiset.sum_cons] at hs₂; omega
    have hA₁_can : A₁.IsCanon := isCanon_child h₁ hA₁_mem
    have hA₂_can : A₂.IsCanon := isCanon_child h₂ hA₂_mem
    have hrem₁_can : ∀ b ∈ rem₁, b.IsCanon := fun b hb =>
      isCanon_child h₁ (Multiset.mem_of_mem_erase hb)
    have hrem₂_can : ∀ b ∈ rem₂, b.IsCanon := fun b hb =>
      isCanon_child h₂ (Multiset.mem_of_mem_erase hb)
    -- Split: `rem₁.card = 1` (Subcase 2b: two branches of size m) vs `2 ≤ rem₁.card` (Subcase 2c)!
    by_cases hrem1 : rem₁.card = 1
    · -- Subcase 2b: `t₁ = mkNode (mpair A₁ B₁)` and `t₂ = mkNode (mpair A₂ B₂)`!
      have hrem2 : rem₂.card = 1 := by
        have := congrArg Multiset.card hrem_sz_eq
        simp only [Multiset.card_map] at this; omega
      obtain ⟨B₁, hB₁_eq⟩ := Multiset.card_eq_one.mp hrem1
      obtain ⟨B₂, hB₂_eq⟩ := Multiset.card_eq_one.mp hrem2
      have hB₁_can : B₁.IsCanon := hrem₁_can B₁ (by rw [hB₁_eq]; simp)
      have hB₂_can : B₂.IsCanon := hrem₂_can B₂ (by rw [hB₂_eq]; simp)
      have hB₁_sz : B₁.size = m := by rw [hB₁_eq] at hrem₁_sum; simpa using hrem₁_sum
      have hB₂_sz : B₂.size = m := by rw [hB₂_eq] at hrem₂_sum; simpa using hrem₂_sum
      have hch₁' : children t₁ = mpair A₁ B₁ := by rw [hch₁, hB₁_eq]; rfl
      have hch₂' : children t₂ = mpair A₂ B₂ := by rw [hch₂, hB₂_eq]; rfl
      have hnp₁' : ¬ (A₁.IsPath ∧ B₁.IsPath) := by
        intro ⟨hpa, hpb⟩
        apply hnp₁
        refine ⟨by simp [CTree.rootDeg, hch₁', mpair], fun b hb => ?_⟩
        rw [hch₁', mem_mpair] at hb
        rcases hb with rfl | rfl <;> assumption
      have hnp₂' : ¬ (A₂.IsPath ∧ B₂.IsPath) := by
        intro ⟨hpa, hpb⟩
        apply hnp₂
        refine ⟨by simp [CTree.rootDeg, hch₂', mpair], fun b hb => ?_⟩
        rw [hch₂', mem_mpair] at hb
        rcases hb with rfl | rfl <;> assumption
      have hdeck_eq : ∀ {t A B : CTree}, t.IsCanon → A.IsCanon → B.IsCanon →
          children t = mpair A B → A.size = m → B.size = m →
          uniDeck n t = (pairDeck A B).map CenSig.bi := by
        intro t A B ht hA hB hcht hsA hsB
        have hAne : A ≠ CTree.leaf := fun h => by rw [h] at hsA; simp [CTree.leaf, CTree.size] at hsA; omega
        have hBne : B ≠ CTree.leaf := fun h => by rw [h] at hsB; simp [CTree.leaf, CTree.size] at hsB; omega
        unfold uniDeck pairDeck
        rw [deleteLeaves_eq_bind, hcht]
        have hmp : mpair A B = A ::ₘ B ::ₘ 0 := rfl
        rw [hmp, Multiset.cons_bind, Multiset.cons_bind, Multiset.zero_bind, add_zero]
        rw [if_neg hAne, if_neg hBne, Multiset.map_add, Multiset.map_add]
        have herA : (A ::ₘ B ::ₘ 0).erase A = {B} := by simp
        have herB : (A ::ₘ B ::ₘ 0).erase B = {A} := by
          rw [Multiset.cons_swap]; simp
        rw [herA, herB]
        congr 1
        · rw [Multiset.map_map, Multiset.map_map]
          apply Multiset.map_congr rfl
          intro A' hA'
          have hA'sz := (mem_deleteLeaves_props hA hA').2.1
          change uniCard n (mkNode (A' ::ₘ ({B} : Multiset CTree))) = CenSig.bi (mpair B (CTree.plus A'))
          have hBmem : B ∈ children (mkNode (A' ::ₘ ({B} : Multiset CTree))) := by simp
          rw [uniCard_of_unique_big hBmem (by omega)]
          · congr 1
            have her : (children (mkNode (A' ::ₘ ({B} : Multiset CTree)))).erase B = {A'} := by
              rw [children_mkNode]
              change (A' ::ₘ B ::ₘ 0).erase B = {A'}
              rw [Multiset.cons_swap]; simp
            rw [her]; rfl
          · intro x hx
            rw [children_mkNode] at hx
            change x ∈ (A' ::ₘ B ::ₘ 0).erase B at hx
            rw [Multiset.cons_swap] at hx
            simp only [Multiset.erase_cons_head, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hx
            subst hx; omega
        · rw [Multiset.map_map, Multiset.map_map]
          apply Multiset.map_congr rfl
          intro B' hB'
          have hB'sz := (mem_deleteLeaves_props hB hB').2.1
          change uniCard n (mkNode (B' ::ₘ ({A} : Multiset CTree))) = CenSig.bi (mpair A (CTree.plus B'))
          have hAmem : A ∈ children (mkNode (B' ::ₘ ({A} : Multiset CTree))) := by simp
          rw [uniCard_of_unique_big hAmem (by omega)]
          · congr 1
            have her : (children (mkNode (B' ::ₘ ({A} : Multiset CTree)))).erase A = {B'} := by
              rw [children_mkNode]
              change (B' ::ₘ A ::ₘ 0).erase A = {B'}
              rw [Multiset.cons_swap]; simp
            rw [her]; rfl
          · intro x hx
            rw [children_mkNode] at hx
            change x ∈ (B' ::ₘ A ::ₘ 0).erase A at hx
            rw [Multiset.cons_swap] at hx
            simp only [Multiset.erase_cons_head, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hx
            subst hx; omega
      have hbi_eq : (pairDeck A₁ B₁).map CenSig.bi = (pairDeck A₂ B₂).map CenSig.bi := by
        rw [← hdeck_eq h₁ hA₁_can hB₁_can hch₁' rfl hB₁_sz,
            ← hdeck_eq h₂ hA₂_can hB₂_can hch₂' hA₂_sz hB₂_sz, hdeck]
      have hpd : pairDeck A₁ B₁ = pairDeck A₂ B₂ := by
        let unBi : CenSig → Multiset CTree := fun s => match s with | .bi p => p | .uni _ => 0
        have := congrArg (Multiset.map unBi) hbi_eq
        simpa [unBi] using this
      have hpair := pairDeck_reconstruct hm_ge2 hA₁_can hB₁_can hA₂_can hB₂_can
        rfl hB₁_sz hA₂_sz hB₂_sz hnp₁' hnp₂' hpd
      rw [← mkNode_children h₁, ← mkNode_children h₂, hch₁', hch₂', hpair]
    · -- Subcase 2c: `2 ≤ rem₁.card` (unique branch of size `m`, remaining branches sum to `m`)!
      have hrem₁_ge2 : 2 ≤ rem₁.card := by
        have hpos : 0 < rem₁.card := by
          rw [Multiset.card_erase_of_mem hA₁_mem]; change 0 < t₁.rootDeg - 1; omega
        omega
      have hrem₂_ge2 : 2 ≤ rem₂.card := by
        have := congrArg Multiset.card hrem_sz_eq
        simp only [Multiset.card_map] at this; omega
      have hrem_lt_m : ∀ {rem : Multiset CTree}, 2 ≤ rem.card → (rem.map CTree.size).sum = m →
          ∀ b ∈ rem, b.size ≤ m - 1 := by
        intro rem hrc hsum b hb
        have hcons := (Multiset.cons_erase hb).symm
        have her_pos : 0 < (rem.erase b).card := by
          rw [Multiset.card_erase_of_mem hb, Nat.pred_eq_sub_one]; omega
        obtain ⟨c, hc⟩ := Multiset.card_pos_iff_exists_mem.mp her_pos
        have hcons2 := (Multiset.cons_erase hc).symm
        rw [hcons, hcons2] at hsum
        simp only [Multiset.map_cons, Multiset.sum_cons] at hsum
        have hpc := size_pos c
        have hpb := size_pos b
        omega
      -- Decompose `uniDeck n t` into unicentroidal cards (from `A`) and bicentroidal cards (from `rem`)!
      have hdecomp : ∀ {t A : CTree} {rem : Multiset CTree},
          t.IsCanon → A.IsCanon → (∀ b ∈ rem, b.IsCanon) →
          children t = A ::ₘ rem → A.size = m → 2 ≤ rem.card → (rem.map CTree.size).sum = m →
          uniDeck n t =
            A.deleteLeaves.map (fun A' => CenSig.uni (mkNode (A' ::ₘ rem))) +
            (mkNode rem).deleteLeaves.map (fun Q => CenSig.bi (mpair A Q)) := by
        intro t A rem ht hA hrem hcht hsA hrc hsum
        have hAne : A ≠ CTree.leaf := fun h => by rw [h] at hsA; simp [CTree.leaf, CTree.size] at hsA; omega
        have hrem_le := hrem_lt_m hrc hsum
        unfold uniDeck
        rw [deleteLeaves_eq_bind, hcht, Multiset.cons_bind, if_neg hAne, Multiset.erase_cons_head,
          Multiset.map_add]
        congr 1
        · rw [Multiset.map_map]
          apply Multiset.map_congr rfl
          intro A' hA'
          have hA'sz := (mem_deleteLeaves_props hA hA').2.1
          change uniCard n (mkNode (A' ::ₘ rem)) = CenSig.uni (mkNode (A' ::ₘ rem))
          apply uniCard_of_all_lt
          intro x hx
          rw [children_mkNode, Multiset.mem_cons] at hx
          rcases hx with rfl | hx
          · omega
          · have := hrem_le x hx; omega
        · rw [deleteLeaves_mkNode, Multiset.map_bind, Multiset.map_bind]
          apply Multiset.bind_congr
          intro b hb
          have her_eq : (A ::ₘ rem).erase b = A ::ₘ rem.erase b := by
            have hne : A ≠ b := fun h => by subst h; have := hrem_le A hb; omega
            rw [Multiset.erase_cons_tail _ hne]
          rw [her_eq]
          by_cases hbl : b = CTree.leaf
          · rw [if_pos hbl, if_pos hbl]
            simp only [Multiset.map_singleton]
            have hAmem : A ∈ children (mkNode (A ::ₘ rem.erase b)) := by simp
            rw [uniCard_of_unique_big hAmem (by omega)]
            · simp
            · intro x hx
              rw [children_mkNode, Multiset.erase_cons_head] at hx
              have := hrem_le x (Multiset.mem_of_mem_erase hx); omega
          · rw [if_neg hbl, if_neg hbl, Multiset.map_map, Multiset.map_map]
            apply Multiset.map_congr rfl
            intro b' hb'
            have hcan_b := hrem b hb
            have hb'sz := (mem_deleteLeaves_props hcan_b hb').2.1
            have hAmem : A ∈ children (mkNode (b' ::ₘ A ::ₘ rem.erase b)) := by simp
            change uniCard n (mkNode (b' ::ₘ A ::ₘ rem.erase b)) =
              CenSig.bi (mpair A (mkNode (b' ::ₘ rem.erase b)))
            rw [uniCard_of_unique_big hAmem (by omega)]
            · congr 1
              have her : (children (mkNode (b' ::ₘ A ::ₘ rem.erase b))).erase A = b' ::ₘ rem.erase b := by
                rw [children_mkNode, Multiset.cons_swap, Multiset.erase_cons_head]
              rw [her]
            · intro x hx
              rw [children_mkNode, Multiset.cons_swap, Multiset.erase_cons_head, Multiset.mem_cons] at hx
              rcases hx with rfl | hx
              · have := hrem_le b hb; omega
              · have := hrem_le x (Multiset.mem_of_mem_erase hx); omega
      have hd1 := hdecomp h₁ hA₁_can hrem₁_can hch₁ rfl hrem₁_ge2 hrem₁_sum
      have hd2 := hdecomp h₂ hA₂_can hrem₂_can hch₂ hA₂_sz hrem₂_ge2 hrem₂_sum
      -- Separate the unicentroidal and bicentroidal cards!
      let isUni : CenSig → Bool := fun s => match s with | .uni _ => true | .bi _ => false
      let unUni : CenSig → CTree := fun s => match s with | .uni t => t | .bi _ => CTree.leaf
      let unBi : CenSig → Multiset CTree := fun s => match s with | .bi p => p | .uni _ => 0
      have huni_cards : A₁.deleteLeaves.map (fun A' => mkNode (A' ::ₘ rem₁)) =
          A₂.deleteLeaves.map (fun A' => mkNode (A' ::ₘ rem₂)) := by
        have h := congrArg (fun M : Multiset CenSig => (M.filter (fun s => isUni s = true)).map unUni) hdeck
        rw [hd1, hd2] at h
        have hf : ∀ (M₁ : Multiset CTree) (M₂ : Multiset (Multiset CTree)),
            ((M₁.map CenSig.uni + M₂.map CenSig.bi).filter (fun s => isUni s = true)).map unUni = M₁ := by
          intro M₁ M₂
          rw [Multiset.filter_add]
          have h1' : (M₁.map CenSig.uni).filter (fun s => isUni s = true) = M₁.map CenSig.uni := by
            rw [Multiset.filter_eq_self]; intro s hs
            obtain ⟨x, _, rfl⟩ := Multiset.mem_map.mp hs; rfl
          have h2' : (M₂.map CenSig.bi).filter (fun s => isUni s = true) = 0 := by
            rw [Multiset.eq_zero_iff_forall_notMem]; intro s hs
            rw [Multiset.mem_filter] at hs
            obtain ⟨x, _, rfl⟩ := Multiset.mem_map.mp hs.1; simp [isUni] at hs
          rw [h1', h2', add_zero, Multiset.map_map]; simp [unUni]
        have h1' := hf (A₁.deleteLeaves.map (fun A' => mkNode (A' ::ₘ rem₁)))
          ((mkNode rem₁).deleteLeaves.map (fun Q => mpair A₁ Q))
        have h2' := hf (A₂.deleteLeaves.map (fun A' => mkNode (A' ::ₘ rem₂)))
          ((mkNode rem₂).deleteLeaves.map (fun Q => mpair A₂ Q))
        simp only [Multiset.map_map, Function.comp_def] at h1' h2'
        rw [← h1', ← h2']
        exact h
      have hbi_cards : (mkNode rem₁).deleteLeaves.map (fun Q => mpair A₁ Q) =
          (mkNode rem₂).deleteLeaves.map (fun Q => mpair A₂ Q) := by
        have h := congrArg (fun M : Multiset CenSig => (M.filter (fun s => isUni s = false)).map unBi) hdeck
        rw [hd1, hd2] at h
        have hf : ∀ (M₁ : Multiset CTree) (M₂ : Multiset (Multiset CTree)),
            ((M₁.map CenSig.uni + M₂.map CenSig.bi).filter (fun s => isUni s = false)).map unBi = M₂ := by
          intro M₁ M₂
          rw [Multiset.filter_add]
          have h1' : (M₁.map CenSig.uni).filter (fun s => isUni s = false) = 0 := by
            rw [Multiset.eq_zero_iff_forall_notMem]; intro s hs
            rw [Multiset.mem_filter] at hs
            obtain ⟨x, _, rfl⟩ := Multiset.mem_map.mp hs.1; simp [isUni] at hs
          have h2' : (M₂.map CenSig.bi).filter (fun s => isUni s = false) = M₂.map CenSig.bi := by
            rw [Multiset.filter_eq_self]; intro s hs
            obtain ⟨x, _, rfl⟩ := Multiset.mem_map.mp hs; rfl
          rw [h1', h2', zero_add, Multiset.map_map]; simp [unBi]
        have h1' := hf (A₁.deleteLeaves.map (fun A' => mkNode (A' ::ₘ rem₁)))
          ((mkNode rem₁).deleteLeaves.map (fun Q => mpair A₁ Q))
        have h2' := hf (A₂.deleteLeaves.map (fun A' => mkNode (A' ::ₘ rem₂)))
          ((mkNode rem₂).deleteLeaves.map (fun Q => mpair A₂ Q))
        simp only [Multiset.map_map, Function.comp_def] at h1' h2'
        rw [← h1', ← h2']
        exact h
      -- Now split: Subcase 2c(i) `∀ b ∈ rem₁, b.size ≤ m - 2` vs Subcase 2c(ii) `∃ b ∈ rem₁, b.size = m - 1`!
      by_cases hbig_rem : ∃ b ∈ rem₁, b.size = m - 1
      · -- Subcase 2c(ii): `rem₁ = mpair B₁ leaf` and `rem₂ = mpair B₂ leaf`, with `B₁.size = B₂.size = m - 1`!
        obtain ⟨B₁, hB₁_mem, hB₁_sz⟩ := hbig_rem
        have hB₂_ex : ∃ B₂ ∈ rem₂, B₂.size = m - 1 := by
          have hmem : m - 1 ∈ rem₁.map CTree.size := by
            rw [← hB₁_sz]; exact Multiset.mem_map_of_mem CTree.size hB₁_mem
          rw [hrem_sz_eq] at hmem
          exact Multiset.mem_map.mp hmem
        obtain ⟨B₂, hB₂_mem, hB₂_sz⟩ := hB₂_ex
        have hrem_eq_pair : ∀ {rem : Multiset CTree} {B : CTree},
            B ∈ rem → B.size = m - 1 → (rem.map CTree.size).sum = m → rem = mpair B CTree.leaf := by
          intro rem B hB hBsz hsum
          have hcons := (Multiset.cons_erase hB).symm
          rw [hcons, Multiset.map_cons, Multiset.sum_cons, hBsz] at hsum
          have her_sum : ((rem.erase B).map CTree.size).sum = 1 := by omega
          have her_ne : rem.erase B ≠ 0 := by
            intro h0; rw [h0] at her_sum; simp at her_sum
          obtain ⟨w, hw⟩ := Multiset.exists_mem_of_ne_zero her_ne
          have hcons2 := (Multiset.cons_erase hw).symm
          rw [hcons2, Multiset.map_cons, Multiset.sum_cons] at her_sum
          have hwp := size_pos w
          have hw1 : w.size = 1 := by omega
          have hw_leaf : w = CTree.leaf := size_eq_one_iff.mp hw1
          have her2_0 : (rem.erase B).erase w = 0 := by
            by_contra hne
            obtain ⟨z, hz⟩ := Multiset.exists_mem_of_ne_zero hne
            have hle := Multiset.single_le_sum (fun _ _ => Nat.zero_le _) z.size
              (Multiset.mem_map_of_mem _ hz)
            have := size_pos z; omega
          rw [hcons, hcons2, her2_0, hw_leaf]; rfl
        have hrem₁_eq : rem₁ = mpair B₁ CTree.leaf := hrem_eq_pair hB₁_mem hB₁_sz hrem₁_sum
        have hrem₂_eq : rem₂ = mpair B₂ CTree.leaf := hrem_eq_pair hB₂_mem hB₂_sz hrem₂_sum
        have hB₁_can : B₁.IsCanon := hrem₁_can B₁ hB₁_mem
        have hB₂_can : B₂.IsCanon := hrem₂_can B₂ hB₂_mem
        by_cases hm2 : m = 2
        · -- `m = 2`: unique canonical tree of size 2 (`plus leaf`) and size 1 (`leaf`)!
          have hsz2_eq : ∀ {X : CTree}, X.IsCanon → X.size = 2 → X = CTree.plus CTree.leaf := by
            intro X hX hXsz
            have hchX : (children X).card = 1 := by
              by_contra hne
              rcases lt_or_gt_of_ne hne with h0 | h2'
              · have h0' : (children X).card = 0 := by omega
                have hemp := Multiset.card_eq_zero.mp h0'
                rw [size_eq_children, hemp] at hXsz; simp at hXsz
              · obtain ⟨x, hx⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < (children X).card)
                obtain ⟨y, hy⟩ := Multiset.card_pos_iff_exists_mem.mp
                  (by rw [Multiset.card_erase_of_mem hx, Nat.pred_eq_sub_one]; omega :
                    0 < ((children X).erase x).card)
                rw [size_eq_children, ← Multiset.cons_erase hx, ← Multiset.cons_erase hy] at hXsz
                simp only [Multiset.map_cons, Multiset.sum_cons] at hXsz
                have := size_pos x; have := size_pos y; omega
            obtain ⟨x, hx⟩ := Multiset.card_eq_one.mp hchX
            have hx1 : x.size = 1 := by rw [size_eq_children, hx] at hXsz; simp at hXsz; omega
            have hxl := size_eq_one_iff.mp hx1
            rw [← mkNode_children hX, hx, hxl]; rfl
          have hAeq : A₁ = A₂ := (hsz2_eq hA₁_can (by omega)).trans (hsz2_eq hA₂_can (by omega)).symm
          have hBeq : B₁ = B₂ := (size_eq_one_iff.mp (by omega)).trans (size_eq_one_iff.mp (by omega)).symm
          rw [← mkNode_children h₁, ← mkNode_children h₂, hch₁, hch₂, hrem₁_eq, hrem₂_eq, hAeq, hBeq]
        · -- `m ≥ 3`, so `B₁.size = B₂.size = m - 1 ≥ 2`!
          have hm3 : 3 ≤ m := by omega
          have hB₁_pos : 0 < B₁.deleteLeaves.card := deleteLeaves_card_pos (by omega)
          have hB₂_pos : 0 < B₂.deleteLeaves.card := deleteLeaves_card_pos (by omega)
          -- Compute `(mkNode (mpair B leaf)).deleteLeaves` explicitly!
          have hdel_pair : ∀ {B : CTree}, 2 ≤ B.size →
              (mkNode (mpair B CTree.leaf)).deleteLeaves =
                CTree.plus B ::ₘ B.deleteLeaves.map (fun B' => mkNode (mpair B' CTree.leaf)) := by
            intro B hBs
            have hBne : B ≠ CTree.leaf := fun h => by rw [h] at hBs; simp [CTree.leaf, CTree.size] at hBs
            rw [deleteLeaves_mkNode]
            change (B ::ₘ CTree.leaf ::ₘ 0).bind _ = _
            rw [Multiset.cons_bind, Multiset.cons_bind, Multiset.zero_bind, add_zero]
            rw [if_neg hBne, if_pos rfl]
            have h1' : (mpair B CTree.leaf).erase B = {CTree.leaf} := by rw [mpair]; simp
            have h2' : (mpair B CTree.leaf).erase CTree.leaf = {B} := by
              rw [mpair, Multiset.cons_swap]; simp
            rw [h1', h2', add_comm]
            rfl
          rw [hrem₁_eq, hrem₂_eq, hdel_pair (by omega), hdel_pair (by omega),
            Multiset.map_cons, Multiset.map_cons, Multiset.map_map, Multiset.map_map] at hbi_cards
          simp only [Function.comp_def] at hbi_cards
          -- Every `Y_v = mkNode (mpair B' leaf)` has `rootDeg = 2`, while `plus B` has `rootDeg = 1`!
          have hdeg_A_pos : ∀ {A : CTree}, A.size = m → 1 ≤ A.rootDeg := by
            intro A hAs
            rw [CTree.rootDeg]; by_contra h0
            have hemp := Multiset.card_eq_zero.mp (by omega : (children A).card = 0)
            rw [size_eq_children, hemp] at hAs; simp at hAs; omega
          have hdA₁_pos := hdeg_A_pos rfl
          have hdA₂_pos := hdeg_A_pos hA₂_sz
          -- Filter by whether a pair contains a tree of `rootDeg = 1`!
          have hmem_deg1 : ∀ {A B : CTree}, 2 ≤ B.size →
              (mpair A (CTree.plus B) ::ₘ
                B.deleteLeaves.map (fun B' => mpair A (mkNode (mpair B' CTree.leaf)))).filter
                (fun p => ∃ x ∈ p, x.rootDeg = 1) =
              if A.rootDeg = 1 then
                mpair A (CTree.plus B) ::ₘ
                  B.deleteLeaves.map (fun B' => mpair A (mkNode (mpair B' CTree.leaf)))
              else {mpair A (CTree.plus B)} := by
            intro A B hBs
            split_ifs with hA1
            · rw [Multiset.filter_eq_self]
              intro p hp
              rcases Multiset.mem_cons.mp hp with rfl | hp'
              · exact ⟨A, mem_mpair.mpr (Or.inl rfl), hA1⟩
              · obtain ⟨B', _, rfl⟩ := Multiset.mem_map.mp hp'
                exact ⟨A, mem_mpair.mpr (Or.inl rfl), hA1⟩
            · rw [Multiset.filter_cons, if_pos ⟨CTree.plus B, mem_mpair.mpr (Or.inr rfl), rootDeg_plus B⟩]
              have h0 : (B.deleteLeaves.map (fun B' => mpair A (mkNode (mpair B' CTree.leaf)))).filter
                  (fun p => ∃ x ∈ p, x.rootDeg = 1) = 0 := by
                rw [Multiset.eq_zero_iff_forall_notMem]
                intro p hp
                rw [Multiset.mem_filter] at hp
                obtain ⟨B', _, rfl⟩ := Multiset.mem_map.mp hp.1
                obtain ⟨x, hx, hxd⟩ := hp.2
                rw [mem_mpair] at hx
                rcases hx with rfl | rfl
                · exact hA1 hxd
                · simp [CTree.rootDeg, mpair] at hxd
              rw [h0]; rfl
          -- Also filter by pairs where BOTH elements have `rootDeg = 1`!
          have hmem_both1 : ∀ {A B : CTree}, 2 ≤ B.size →
              (mpair A (CTree.plus B) ::ₘ
                B.deleteLeaves.map (fun B' => mpair A (mkNode (mpair B' CTree.leaf)))).filter
                (fun p => ∀ x ∈ p, x.rootDeg = 1) =
              if A.rootDeg = 1 then {mpair A (CTree.plus B)} else 0 := by
            intro A B hBs
            rw [Multiset.filter_cons]
            have htail : (B.deleteLeaves.map (fun B' => mpair A (mkNode (mpair B' CTree.leaf)))).filter
                (fun p => ∀ x ∈ p, x.rootDeg = 1) = 0 := by
              rw [Multiset.eq_zero_iff_forall_notMem]
              intro p hp
              rw [Multiset.mem_filter] at hp
              obtain ⟨B', _, rfl⟩ := Multiset.mem_map.mp hp.1
              have h2' := hp.2 (mkNode (mpair B' CTree.leaf)) (mem_mpair.mpr (Or.inr rfl))
              simp [CTree.rootDeg, mpair] at h2'
            rw [htail]
            by_cases hA1 : A.rootDeg = 1
            · rw [if_pos hA1, if_pos]
              · rfl
              · intro x hx; rw [mem_mpair] at hx
                rcases hx with rfl | rfl
                · exact hA1
                · exact rootDeg_plus B
            · rw [if_neg hA1, if_neg]
              · simp
              · intro hcond; exact hA1 (hcond A (mem_mpair.mpr (Or.inl rfl)))
          have hboth1_eq := congrArg (Multiset.filter (fun p : Multiset CTree => ∀ x ∈ p, x.rootDeg = 1)) hbi_cards
          rw [hmem_both1 (by omega), hmem_both1 (by omega)] at hboth1_eq
          by_cases hA1_1 : A₁.rootDeg = 1
          · -- `A₁.rootDeg = 1` → `A₂.rootDeg = 1` too!
            have hA2_1 : A₂.rootDeg = 1 := by
              by_contra hne
              rw [if_pos hA1_1, if_neg hne] at hboth1_eq
              simp at hboth1_eq
            rw [if_pos hA1_1, if_pos hA2_1] at hboth1_eq
            have hpair11 : mpair A₁ (CTree.plus B₁) = mpair A₂ (CTree.plus B₂) := by
              simpa using hboth1_eq
            -- Pick any `{1, 2}` card to recover `A₁ = A₂`!
            have h12_eq := congrArg (Multiset.filter (fun p : Multiset CTree => ∃ x ∈ p, x.rootDeg = 2)) hbi_cards
            have hf12 : ∀ {A B : CTree}, A.rootDeg = 1 →
                (mpair A (CTree.plus B) ::ₘ
                  B.deleteLeaves.map (fun B' => mpair A (mkNode (mpair B' CTree.leaf)))).filter
                  (fun p => ∃ x ∈ p, x.rootDeg = 2) =
                B.deleteLeaves.map (fun B' => mpair A (mkNode (mpair B' CTree.leaf))) := by
              intro A B hA1
              rw [Multiset.filter_cons, if_neg]
              · rw [zero_add, Multiset.filter_eq_self]
                intro p hp
                obtain ⟨B', _, rfl⟩ := Multiset.mem_map.mp hp
                exact ⟨mkNode (mpair B' CTree.leaf), mem_mpair.mpr (Or.inr rfl), by simp [CTree.rootDeg, mpair]⟩
              · rintro ⟨x, hx, hxd⟩
                rw [mem_mpair] at hx
                rcases hx with rfl | rfl
                · omega
                · rw [rootDeg_plus] at hxd; omega
            rw [hf12 hA1_1, hf12 hA2_1] at h12_eq
            obtain ⟨B'₁, hB'₁⟩ := Multiset.card_pos_iff_exists_mem.mp hB₁_pos
            have hmem : mpair A₁ (mkNode (mpair B'₁ CTree.leaf)) ∈
                B₂.deleteLeaves.map (fun B' => mpair A₂ (mkNode (mpair B' CTree.leaf))) := by
              rw [← h12_eq]; exact Multiset.mem_map_of_mem _ hB'₁
            obtain ⟨B'₂, _, heq⟩ := Multiset.mem_map.mp hmem
            have hA₁_in : A₁ ∈ mpair A₂ (mkNode (mpair B'₂ CTree.leaf)) := by
              rw [heq]; simp
            rw [mem_mpair] at hA₁_in
            have hAeq : A₁ = A₂ := by
              rcases hA₁_in with h | h
              · exact h
              · exfalso; rw [h] at hA1_1; simp [CTree.rootDeg, mpair] at hA1_1
            subst hAeq
            have hBeq_plus : CTree.plus B₁ = CTree.plus B₂ := by
              have h1' : (CTree.plus B₁ ::ₘ (0 : Multiset CTree)) = CTree.plus B₂ ::ₘ 0 :=
                (Multiset.cons_inj_right A₁).mp (by simpa [mpair] using hpair11)
              simpa using h1'
            have hBeq : B₁ = B₂ := plus_inj.mp hBeq_plus
            rw [← mkNode_children h₁, ← mkNode_children h₂, hch₁, hch₂, hrem₁_eq, hrem₂_eq, hBeq]
          · -- `A₁.rootDeg ≥ 2` → `A₂.rootDeg ≥ 2` too! Unique card with a `rootDeg = 1` element is `{A, plus B}`!
            have hA2_ne1 : A₂.rootDeg ≠ 1 := by
              intro hA2_1
              rw [if_neg hA1_1, if_pos hA2_1] at hboth1_eq
              simp at hboth1_eq
            have hdeg1_eq := congrArg (Multiset.filter (fun p : Multiset CTree => ∃ x ∈ p, x.rootDeg = 1)) hbi_cards
            rw [hmem_deg1 (by omega), hmem_deg1 (by omega), if_neg hA1_1, if_neg hA2_ne1] at hdeg1_eq
            have hpair1 : mpair A₁ (CTree.plus B₁) = mpair A₂ (CTree.plus B₂) := by
              simpa using hdeg1_eq
            have hA₁_in : A₁ ∈ mpair A₂ (CTree.plus B₂) := by rw [← hpair1]; simp
            rw [mem_mpair] at hA₁_in
            have hAeq : A₁ = A₂ := by
              rcases hA₁_in with h | h
              · exact h
              · exfalso; rw [h, rootDeg_plus] at hA1_1; exact hA1_1 rfl
            subst hAeq
            have hBeq_plus : CTree.plus B₁ = CTree.plus B₂ := by
              have h1' : (CTree.plus B₁ ::ₘ (0 : Multiset CTree)) = CTree.plus B₂ ::ₘ 0 :=
                (Multiset.cons_inj_right A₁).mp (by simpa [mpair] using hpair1)
              simpa using h1'
            have hBeq : B₁ = B₂ := plus_inj.mp hBeq_plus
            rw [← mkNode_children h₁, ← mkNode_children h₂, hch₁, hch₂, hrem₁_eq, hrem₂_eq, hBeq]
      · -- Subcase 2c(i): every `b ∈ rem₁` (and `rem₂`) has `b.size ≤ m - 2`!
        push Not at hbig_rem
        have hrem₁_lt : ∀ b ∈ rem₁, b.size ≠ m - 1 := hbig_rem
        have hrem₂_lt : ∀ b ∈ rem₂, b.size ≠ m - 1 := by
          intro b hb hbe
          have hmem : m - 1 ∈ rem₂.map CTree.size := by
            rw [← hbe]; exact Multiset.mem_map_of_mem _ hb
          rw [← hrem_sz_eq] at hmem
          obtain ⟨c, hc, hcs⟩ := Multiset.mem_map.mp hmem
          exact hrem₁_lt c hc hcs
        have hA₁_pos : 0 < A₁.deleteLeaves.card := deleteLeaves_card_pos (by omega)
        obtain ⟨A'₁, hA'₁⟩ := Multiset.card_pos_iff_exists_mem.mp hA₁_pos
        have hmem : mkNode (A'₁ ::ₘ rem₁) ∈ A₂.deleteLeaves.map (fun A' => mkNode (A' ::ₘ rem₂)) := by
          rw [← huni_cards]; exact Multiset.mem_map_of_mem _ hA'₁
        obtain ⟨A'₂, hA'₂, heq⟩ := Multiset.mem_map.mp hmem
        have hA'₁_sz : A'₁.size = m - 1 := by
          have := (mem_deleteLeaves_props hA₁_can hA'₁).2.1; omega
        have hA'₂_sz : A'₂.size = m - 1 := by
          have := (mem_deleteLeaves_props hA₂_can hA'₂).2.1; omega
        have hrem_eq : rem₁ = rem₂ := by
          have hf := congrArg (fun t : CTree => (children t).filter (fun b => b.size ≠ m - 1)) heq
          simp only [children_mkNode, Multiset.filter_cons, if_neg (by omega : ¬ A'₁.size ≠ m - 1),
            if_neg (by omega : ¬ A'₂.size ≠ m - 1), zero_add] at hf
          rw [Multiset.filter_eq_self.mpr hrem₁_lt, Multiset.filter_eq_self.mpr hrem₂_lt] at hf
          exact hf.symm
        rw [hrem_eq] at hbi_cards
        have hrem₂_del_pos : 0 < (mkNode rem₂).deleteLeaves.card := by
          apply deleteLeaves_card_pos
          rw [size_mkNode, hrem₂_sum]; omega
        have hAeq : A₁ = A₂ := single_of_pair_cancel hrem₂_del_pos hbi_cards
        rw [← mkNode_children h₁, ← mkNode_children h₂, hch₁, hch₂, hrem_eq, hAeq]
  · -- Subcase 2a: NO branch has `2 * b.size = n - 1` → every card is unicentroidal!
    push Not at hbig
    have hlt₁ : ∀ b ∈ children t₁, 2 * b.size < n - 1 := by
      intro b hb
      have h1' := hcen₁ b hb
      have h2' := hbig b hb
      omega
    have hlt₂ : ∀ b ∈ children t₂, 2 * b.size < n - 1 := by
      intro b hb
      have h1' := hcen₂ b hb
      have hmem : b.size ∈ (children t₂).map CTree.size := Multiset.mem_map_of_mem _ hb
      rw [← hbsz] at hmem
      obtain ⟨c, hc, hcs⟩ := Multiset.mem_map.mp hmem
      have h2' := hbig c hc
      omega
    have huni_only : ∀ {t : CTree}, t.IsCanon → (∀ b ∈ children t, 2 * b.size < n - 1) →
        uniDeck n t = t.deleteLeaves.map CenSig.uni := by
      intro t ht hlt
      unfold uniDeck
      apply Multiset.map_congr rfl
      intro t' ht'
      apply uniCard_of_all_lt
      intro a ha
      rw [deleteLeaves_eq_bind, Multiset.mem_bind] at ht'
      obtain ⟨c, hc, htin⟩ := ht'
      by_cases hcl : c = CTree.leaf
      · rw [if_pos hcl, Multiset.mem_singleton] at htin
        subst htin
        rw [children_mkNode] at ha
        exact hlt a (Multiset.mem_of_mem_erase ha)
      · rw [if_neg hcl, Multiset.mem_map] at htin
        obtain ⟨c', hc', rfl⟩ := htin
        rw [children_mkNode, Multiset.mem_cons] at ha
        rcases ha with rfl | ha'
        · have := (mem_deleteLeaves_props (isCanon_child ht hc) hc').2.1
          have := hlt c hc; omega
        · exact hlt a (Multiset.mem_of_mem_erase ha')
    rw [huni_only h₁ hlt₁, huni_only h₂ hlt₂] at hdeck
    let unUni : CenSig → CTree := fun s => match s with | .uni t => t | .bi _ => CTree.leaf
    have hdel : t₁.deleteLeaves = t₂.deleteLeaves := by
      have := congrArg (Multiset.map unUni) hdeck
      simpa [unUni] using this
    exact deleteLeaves_injective h₁ h₂ hd₁ hd₂ hdel

end Kelly

/-! ### Section 3: Finite Trees, Branch Decomposition, and Centroid Dichotomy -/

namespace Kelly

section TreeBasics
open Classical

lemma edge_card_iso {α β : Type} [Fintype α] [Fintype β]
    {G : SimpleGraph α} {H : SimpleGraph β} (φ : G ≃g H) :
    G.edgeFinset.card = H.edgeFinset.card := by
  classical
  apply Finset.card_bij (fun e _ => Sym2.map φ e)
  · intro e he
    rw [SimpleGraph.mem_edgeFinset] at he ⊢
    induction e using Sym2.ind with
    | _ a b => exact φ.map_rel_iff.mpr he
  · intro e₁ _ e₂ _ h
    exact Sym2.map.injective φ.injective h
  · intro e he
    rw [SimpleGraph.mem_edgeFinset] at he
    refine ⟨Sym2.map φ.symm e, SimpleGraph.mem_edgeFinset.mpr ?_, ?_⟩
    · induction e using Sym2.ind with
      | _ a b => exact φ.symm.map_rel_iff.mpr he
    · rw [Sym2.map_map]
      have hid : (φ : α → β) ∘ (φ.symm : β → α) = id := by ext x; simp
      rw [hid, Sym2.map_id]; rfl

lemma edge_card_induce_ne {V : Type} [Fintype V] (G : SimpleGraph V) (v : V) :
    G.edgeFinset.card = (G.induce {u : V | u ≠ v}).edgeFinset.card + G.degree v := by
  classical
  let E_not : Finset (Sym2 V) := G.edgeFinset.filter (fun e => v ∉ e)
  let E_inc : Finset (Sym2 V) := G.edgeFinset.filter (fun e => v ∈ e)
  have hsplit : G.edgeFinset.card = E_not.card + E_inc.card := by
    have hdisj : Disjoint E_not E_inc := by
      rw [Finset.disjoint_left]; intro e h1 h2
      exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hunion : E_not ∪ E_inc = G.edgeFinset := by
      ext e; simp only [E_not, E_inc, Finset.mem_union, Finset.mem_filter]; tauto
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have h1 : E_not.card = (G.induce {u : V | u ≠ v}).edgeFinset.card := by
    symm
    apply Finset.card_bij (fun e _ => Sym2.map Subtype.val e)
    · intro e he
      rw [SimpleGraph.mem_edgeFinset] at he
      rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset]
      induction e using Sym2.ind with
      | _ a b =>
        refine ⟨he, ?_⟩
        simp only [Sym2.map_mk, Sym2.mem_iff, not_or]
        exact ⟨a.2.symm, b.2.symm⟩
    · intro e₁ _ e₂ _ h
      exact Sym2.map.injective Subtype.val_injective h
    · intro e he
      rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he
      induction e using Sym2.ind with
      | _ a b =>
        have ha : a ≠ v := fun h => he.2 (by simp [h])
        have hb : b ≠ v := fun h => he.2 (by simp [h])
        exact ⟨s(⟨a, ha⟩, ⟨b, hb⟩), SimpleGraph.mem_edgeFinset.mpr he.1, rfl⟩
  have h2 : E_inc.card = G.degree v := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    symm
    apply Finset.card_bij (fun u _ => s(v, u))
    · intro u hu
      rw [SimpleGraph.mem_neighborFinset] at hu
      exact Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hu, by simp⟩
    · intro u₁ _ u₂ _ h
      simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
      rcases h with ⟨_, h⟩ | ⟨rfl, rfl⟩
      · exact h
      · rfl
    · intro e he
      rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he
      induction e using Sym2.ind with
      | _ a b =>
        rcases Sym2.mem_iff.mp he.2 with rfl | rfl
        · exact ⟨b, (SimpleGraph.mem_neighborFinset G v b).mpr he.1, rfl⟩
        · exact ⟨a, (SimpleGraph.mem_neighborFinset G v a).mpr he.1.symm, Sym2.eq_swap⟩
  rw [hsplit, h1, h2]

lemma kelly_trees_both {V : Type} [Fintype V] (hV : 5 ≤ Fintype.card V)
    (G H : SimpleGraph V) (σ : V ≃ V)
    (hσ : ∀ v : V, Nonempty ((G.induce {u : V | u ≠ v}) ≃g (H.induce {u : V | u ≠ σ v})))
    (hGc : G.Connected) (hHc : H.Connected) (hGa : G.IsAcyclic) :
    G.IsTree ∧ H.IsTree ∧ ∀ v : V, G.degree v = H.degree (σ v) := by
  classical
  have hGt : G.IsTree := ⟨hGc, hGa⟩
  have hsum : ∀ K : SimpleGraph V,
      Fintype.card V * K.edgeFinset.card =
        (∑ v : V, (K.induce {u : V | u ≠ v}).edgeFinset.card) + 2 * K.edgeFinset.card := by
    intro K
    have h1 : ∑ _v : V, K.edgeFinset.card =
        ∑ v : V, ((K.induce {u : V | u ≠ v}).edgeFinset.card + K.degree v) :=
      Finset.sum_congr rfl (fun v _ => edge_card_induce_ne K v)
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Finset.sum_add_distrib,
      SimpleGraph.sum_degrees_eq_twice_card_edges] at h1
    exact h1
  have hcard_eq : ∀ v : V, (G.induce {u : V | u ≠ v}).edgeFinset.card =
      (H.induce {u : V | u ≠ σ v}).edgeFinset.card := by
    intro v
    obtain ⟨φ⟩ := hσ v
    exact edge_card_iso φ
  have hsum_eq : (∑ v : V, (G.induce {u : V | u ≠ v}).edgeFinset.card) =
      ∑ v : V, (H.induce {u : V | u ≠ v}).edgeFinset.card := by
    calc ∑ v : V, (G.induce {u : V | u ≠ v}).edgeFinset.card
        = ∑ v : V, (H.induce {u : V | u ≠ σ v}).edgeFinset.card :=
          Finset.sum_congr rfl (fun v _ => hcard_eq v)
      _ = ∑ w : V, (H.induce {u : V | u ≠ w}).edgeFinset.card :=
          Equiv.sum_comp σ (fun w => (H.induce {u : V | u ≠ w}).edgeFinset.card)
  have hG_sum := hsum G
  have hH_sum := hsum H
  have hedge_eq : G.edgeFinset.card = H.edgeFinset.card := by
    have hmul : (Fintype.card V - 2) * G.edgeFinset.card =
        (Fintype.card V - 2) * H.edgeFinset.card := by
      have hsub : ∀ k : ℕ, (Fintype.card V - 2) * k + 2 * k = Fintype.card V * k := by
        intro k; rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      have h1 := hsub G.edgeFinset.card
      have h2 := hsub H.edgeFinset.card
      omega
    exact Nat.eq_of_mul_eq_mul_left (by omega) hmul
  have hHt : H.IsTree := by
    rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨hHc, ?_⟩
    have hGe := hGt.card_edgeFinset
    rw [hedge_eq] at hGe
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    simpa [SimpleGraph.edgeFinset] using hGe
  have hdeg : ∀ v : V, G.degree v = H.degree (σ v) := by
    intro v
    have h1 := edge_card_induce_ne G v
    have h2 := edge_card_induce_ne H (σ v)
    have h3 := hcard_eq v
    omega
  exact ⟨hGt, hHt, hdeg⟩

/-- The branch of `T` at `v` containing `u`: the connected component of `T - v` containing `u`. -/
noncomputable def branch {W : Type} [Fintype W] (T : SimpleGraph W) (v u : W) : Finset W :=
  Finset.univ.filter fun x : W =>
    ∃ (hx : x ≠ v) (hu : u ≠ v), (T.induce {y : W | y ≠ v}).Reachable ⟨u, hu⟩ ⟨x, hx⟩

lemma notMem_branch_self {W : Type} [Fintype W] (T : SimpleGraph W) (v u : W) :
    v ∉ branch T v u := by
  simp only [branch, Finset.mem_filter, Finset.mem_univ, true_and]
  rintro ⟨hv, _⟩
  exact hv rfl

lemma mem_branch_self {W : Type} [Fintype W] {T : SimpleGraph W} {v u : W} (hvu : T.Adj v u) :
    u ∈ branch T v u := by
  simp only [branch, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨T.ne_of_adj hvu.symm, T.ne_of_adj hvu.symm, SimpleGraph.Reachable.refl _⟩

lemma branch_closed {W : Type} [Fintype W] {T : SimpleGraph W} {v u x y : W}
    (hx : x ∈ branch T v u) (hxy : T.Adj x y) (hyv : y ≠ v) :
    y ∈ branch T v u := by
  simp only [branch, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  obtain ⟨hx', hu', hr⟩ := hx
  exact ⟨hyv, hu', hr.trans (SimpleGraph.Adj.reachable (show (T.induce {z | z ≠ v}).Adj ⟨x, hx'⟩ ⟨y, hyv⟩ from hxy))⟩

lemma branch_symm_mem {W : Type} [Fintype W] {T : SimpleGraph W} {v u x : W}
    (hx : x ∈ branch T v u) : branch T v x = branch T v u := by
  simp only [branch, Finset.mem_filter, Finset.mem_univ, true_and] at hx
  obtain ⟨hx', hu', hr⟩ := hx
  ext z
  simp only [branch, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hz, _, hr2⟩; exact ⟨hz, hu', hr.trans hr2⟩
  · rintro ⟨hz, _, hr2⟩; exact ⟨hz, hx', hr.symm.trans hr2⟩

private lemma walk_lift_induce {W : Type} {T : SimpleGraph W} {S : Set W} :
    ∀ {a b : W} (p : T.Walk a b), (∀ x ∈ p.support, x ∈ S) →
      ∃ (ha : a ∈ S) (hb : b ∈ S), (T.induce S).Reachable ⟨a, ha⟩ ⟨b, hb⟩
  | a, _, .nil, hs =>
    have ha : a ∈ S := hs a (by simp)
    ⟨ha, ha, SimpleGraph.Reachable.refl _⟩
  | a, _, .cons h q, hs => by
    have ha : a ∈ S := hs a (by simp)
    obtain ⟨hm, hb, hr⟩ := walk_lift_induce q (fun x hx => hs x (by simp [hx]))
    exact ⟨ha, hb, (SimpleGraph.Adj.reachable (show (T.induce S).Adj ⟨a, ha⟩ ⟨_, hm⟩ from h)).trans hr⟩

private def walkOfInduce {W : Type} {T : SimpleGraph W} {S : Set W} :
    ∀ {a b : S}, (T.induce S).Walk a b → T.Walk a.1 b.1
  | _, _, .nil => .nil
  | a, _, @SimpleGraph.Walk.cons _ _ _ m _ h q => .cons (show T.Adj a.1 m.1 from h) (walkOfInduce q)

private lemma walkOfInduce_length {W : Type} {T : SimpleGraph W} {S : Set W}
    {a b : S} (p : (T.induce S).Walk a b) : (walkOfInduce p).length = p.length := by
  induction p with
  | nil => rfl
  | cons _ _ ih => rw [walkOfInduce, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_cons, ih]

private lemma walkOfInduce_support {W : Type} {T : SimpleGraph W} {S : Set W}
    {a b : S} (p : (T.induce S).Walk a b) :
    (walkOfInduce p).support = p.support.map Subtype.val := by
  induction p with
  | nil => rfl
  | cons _ _ ih =>
    rw [walkOfInduce, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_cons, List.map_cons, ih]

private lemma walkOfInduce_isPath {W : Type} {T : SimpleGraph W} {S : Set W}
    {a b : S} {p : (T.induce S).Walk a b} (hp : p.IsPath) : (walkOfInduce p).IsPath := by
  rw [SimpleGraph.Walk.isPath_def, walkOfInduce_support]
  exact hp.support_nodup.map Subtype.val_injective

lemma isAcyclic_induce {W : Type} {T : SimpleGraph W} (hA : T.IsAcyclic) (S : Set W) :
    (T.induce S).IsAcyclic := by
  intro v p hp
  exact hA (p.map (SimpleGraph.Embedding.induce (G := T) S).toHom)
    (hp.map (SimpleGraph.Embedding.induce (G := T) S).injective)

lemma branch_disjoint {W : Type} [Fintype W] {T : SimpleGraph W} (hT : T.IsTree)
    {v u₁ u₂ : W} (h1 : T.Adj v u₁) (h2 : T.Adj v u₂) (hne : u₁ ≠ u₂) :
    Disjoint (branch T v u₁) (branch T v u₂) := by
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  simp only [branch, Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
  obtain ⟨hx, hu1, hr1⟩ := hx1
  obtain ⟨_, hu2, hr2⟩ := hx2
  obtain ⟨w⟩ := hr1.trans hr2.symm
  let p := w.toPath
  have hv_not : v ∉ (walkOfInduce p.1).support := by
    rw [walkOfInduce_support]
    intro hv
    obtain ⟨z, _, hzv⟩ := List.mem_map.mp hv
    exact z.2 hzv
  have hpath1 : (SimpleGraph.Walk.cons h1 (walkOfInduce p.1)).IsPath :=
    SimpleGraph.Walk.IsPath.cons (walkOfInduce_isPath p.2) hv_not
  have hpath2 : (SimpleGraph.Walk.cons h2 SimpleGraph.Walk.nil).IsPath :=
    SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by
      rw [SimpleGraph.Walk.support_nil, List.mem_singleton]
      exact T.ne_of_adj h2)
  have heq := (hT.existsUnique_path v u₂).unique hpath1 hpath2
  have hlen := congrArg SimpleGraph.Walk.length heq
  rw [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil,
    walkOfInduce_length] at hlen
  have hne' : (⟨u₁, hu1⟩ : {y : W | y ≠ v}) ≠ ⟨u₂, hu2⟩ := fun h => hne (congrArg Subtype.val h)
  have hpos : 0 < p.1.length := by
    by_contra h0
    have h0' : p.1.length = 0 := by omega
    exact hne' (SimpleGraph.Walk.eq_of_length_eq_zero h0')
  omega

lemma mem_branch_of_ne {W : Type} [Fintype W] {T : SimpleGraph W} (hT : T.IsTree)
    {v x : W} (hxv : x ≠ v) :
    ∃ u ∈ T.neighborFinset v, x ∈ branch T v u := by
  obtain ⟨p, hp, _⟩ := hT.existsUnique_path v x
  cases p with
  | nil => exact absurd rfl hxv
  | @cons _ u _ hvu q =>
    have hq_not_v : v ∉ q.support := by
      have hnd := hp.support_nodup
      rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.1
    obtain ⟨hu, hx, hr⟩ := walk_lift_induce (S := {y : W | y ≠ v}) q (fun z hz hzv => hq_not_v (hzv ▸ hz))
    exact ⟨u, (SimpleGraph.mem_neighborFinset T v u).mpr hvu,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx, hu, hr⟩⟩

lemma branch_isTree {W : Type} [Fintype W] {T : SimpleGraph W} (hT : T.IsTree)
    {v u : W} (hvu : T.Adj v u) :
    (T.induce (branch T v u : Set W)).IsTree := by
  refine ⟨?_, isAcyclic_induce hT.isAcyclic _⟩
  have hne : Nonempty (branch T v u : Set W) := ⟨⟨u, mem_branch_self hvu⟩⟩
  refine ⟨fun a b => ?_⟩
  have hto_u : ∀ z : (branch T v u : Set W),
      (T.induce (branch T v u : Set W)).Reachable ⟨u, mem_branch_self hvu⟩ z := by
    intro ⟨z, hz⟩
    have hz' := hz
    simp only [Finset.mem_coe, branch, Finset.mem_filter, Finset.mem_univ, true_and] at hz'
    obtain ⟨hzv, huv, ⟨w⟩⟩ := hz'
    have hlift : ∀ {x y : {t : W | t ≠ v}} (q : (T.induce {t : W | t ≠ v}).Walk x y),
        x.1 ∈ branch T v u →
        ∃ (hx : x.1 ∈ branch T v u) (hy : y.1 ∈ branch T v u),
          (T.induce (branch T v u : Set W)).Reachable ⟨x.1, hx⟩ ⟨y.1, hy⟩ := by
      intro x y q
      induction q with
      | nil => intro hx; exact ⟨hx, hx, SimpleGraph.Reachable.refl _⟩
      | @cons x m y hxm q ih =>
        intro hx
        have hm : m.1 ∈ branch T v u := branch_closed hx hxm m.2
        obtain ⟨_, hy, hr⟩ := ih hm
        exact ⟨hx, hy, (SimpleGraph.Adj.reachable (show (T.induce (branch T v u : Set W)).Adj ⟨x.1, hx⟩ ⟨m.1, hm⟩ from hxm)).trans hr⟩
    obtain ⟨_, _, hr⟩ := hlift w (mem_branch_self hvu)
    exact hr
  exact (hto_u a).symm.trans (hto_u b)

lemma branch_partition {W : Type} [Fintype W] {T : SimpleGraph W} (hT : T.IsTree) (v : W) :
    (T.neighborFinset v).biUnion (branch T v) = Finset.univ.erase v := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_erase, Finset.mem_univ, and_true]
  constructor
  · rintro ⟨u, _, hxu⟩ hxv
    exact notMem_branch_self T v u (hxv ▸ hxu)
  · exact mem_branch_of_ne hT

lemma sum_branch_card {W : Type} [Fintype W] {T : SimpleGraph W} (hT : T.IsTree) (v : W) :
    ∑ u ∈ T.neighborFinset v, (branch T v u).card = Fintype.card W - 1 := by
  rw [← Finset.card_biUnion]
  · rw [branch_partition hT v, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
  · intro u₁ hu₁ u₂ hu₂ hne
    exact branch_disjoint hT ((SimpleGraph.mem_neighborFinset T v u₁).mp hu₁)
      ((SimpleGraph.mem_neighborFinset T v u₂).mp hu₂) hne

lemma branch_edge_compl {W : Type} [Fintype W] {T : SimpleGraph W} (hT : T.IsTree)
    {v u : W} (hvu : T.Adj v u) :
    Disjoint (branch T v u) (branch T u v) ∧ branch T v u ∪ branch T u v = Finset.univ := by
  constructor
  · rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [branch, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    obtain ⟨hxv, huv, ⟨w1⟩⟩ := h1
    obtain ⟨hxu, hvu', ⟨w2⟩⟩ := h2
    let p1 := w1.toPath
    let p2 := w2.toPath
    have hp1 : (SimpleGraph.Walk.cons hvu (walkOfInduce p1.1)).IsPath := by
      refine SimpleGraph.Walk.IsPath.cons (walkOfInduce_isPath p1.2) ?_
      rw [walkOfInduce_support]
      intro hv; obtain ⟨z, _, hzv⟩ := List.mem_map.mp hv; exact z.2 hzv
    have hp2 : (walkOfInduce p2.1).IsPath := walkOfInduce_isPath p2.2
    have heq := (hT.existsUnique_path v x).unique hp1 hp2
    have hsup_eq := congrArg SimpleGraph.Walk.support heq
    have hu_in : u ∈ (SimpleGraph.Walk.cons hvu (walkOfInduce p1.1)).support := by
      rw [SimpleGraph.Walk.support_cons]
      exact List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support _)
    rw [hsup_eq, walkOfInduce_support] at hu_in
    obtain ⟨z, _, hzu⟩ := List.mem_map.mp hu_in
    exact z.2 hzu
  · ext x
    simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    by_cases hxv : x = v
    · subst hxv; exact Or.inr (mem_branch_self hvu.symm)
    · obtain ⟨w, hw, hxw⟩ := mem_branch_of_ne hT hxv
      have hvw : T.Adj v w := (SimpleGraph.mem_neighborFinset T v w).mp hw
      by_cases hwu : w = u
      · subst hwu; exact Or.inl hxw
      · right
        have hdisj := branch_disjoint hT hvw hvu hwu
        simp only [branch, Finset.mem_filter, Finset.mem_univ, true_and] at hxw
        obtain ⟨_, hwv, ⟨q⟩⟩ := hxw
        have hlift : ∀ {a b : {y : W | y ≠ v}} (r : (T.induce {y : W | y ≠ v}).Walk a b),
            a.1 ∈ branch T v w →
            a.1 ∈ branch T u v → b.1 ∈ branch T u v := by
          intro a b r
          induction r with
          | nil => intro _ ha; exact ha
          | @cons a m b ham r ih =>
            intro ha_w ha_u
            have hm_w : m.1 ∈ branch T v w := branch_closed ha_w ham m.2
            have hm_ne_u : m.1 ≠ u := fun h =>
              Finset.disjoint_left.mp hdisj hm_w (h.symm ▸ mem_branch_self hvu)
            exact ih hm_w (branch_closed ha_u ham hm_ne_u)
        have hw_in : w ∈ branch T u v :=
          branch_closed (mem_branch_self hvu.symm) hvw hwu
        exact hlift q (mem_branch_self hvw) hw_in

lemma card_branch_add_symm {W : Type} [Fintype W] {T : SimpleGraph W} (hT : T.IsTree)
    {v u : W} (hvu : T.Adj v u) :
    (branch T v u).card + (branch T u v).card = Fintype.card W := by
  obtain ⟨hd, hu⟩ := branch_edge_compl hT hvu
  rw [← Finset.card_union_of_disjoint hd, hu, Finset.card_univ]

lemma branch_subset_of_adj {W : Type} [Fintype W] {T : SimpleGraph W} (hT : T.IsTree)
    {v u w : W} (hvu : T.Adj v u) (huw : T.Adj u w) (hwv : w ≠ v) :
    branch T u w ⊆ (branch T v u).erase u := by
  intro x hx
  have hxne : x ≠ u := fun h => notMem_branch_self T u w (h ▸ hx)
  refine Finset.mem_erase.mpr ⟨hxne, ?_⟩
  have hdisj := branch_disjoint hT huw hvu.symm hwv
  have hnot_v : x ∉ branch T u v := fun hv => Finset.disjoint_left.mp hdisj hx hv
  obtain ⟨_, hunion⟩ := branch_edge_compl hT hvu
  have hx_in : x ∈ branch T v u ∪ branch T u v := hunion ▸ Finset.mem_univ x
  exact (Finset.mem_union.mp hx_in).resolve_right hnot_v

lemma induce_ne_connected_iff {W : Type} [Fintype W] {T : SimpleGraph W} (hT : T.IsTree)
    (hW : 2 ≤ Fintype.card W) (v : W) :
    (T.induce {x : W | x ≠ v}).Connected ↔ T.degree v = 1 := by
  classical
  have hdeg_pos : 1 ≤ T.degree v := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hpos : 0 < (Finset.univ.erase v).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]; omega
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
    obtain ⟨u, hu, _⟩ := mem_branch_of_ne hT (Finset.mem_erase.mp hx).1
    exact Finset.card_pos.mpr ⟨u, hu⟩
  constructor
  · intro hconn
    by_contra hne
    have hge2 : 2 ≤ (T.neighborFinset v).card := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]; omega
    obtain ⟨u₁, hu₁⟩ := Finset.card_pos.mp (by omega : 0 < (T.neighborFinset v).card)
    obtain ⟨u₂, hu₂⟩ := Finset.card_pos.mp
      (by rw [Finset.card_erase_of_mem hu₁]; omega : 0 < ((T.neighborFinset v).erase u₁).card)
    have hne12 : u₁ ≠ u₂ := (Finset.mem_erase.mp hu₂).1.symm
    have hu₂' : u₂ ∈ T.neighborFinset v := Finset.mem_of_mem_erase hu₂
    have h1 : T.Adj v u₁ := (SimpleGraph.mem_neighborFinset T v u₁).mp hu₁
    have h2 : T.Adj v u₂ := (SimpleGraph.mem_neighborFinset T v u₂).mp hu₂'
    have hreach := hconn.preconnected ⟨u₁, T.ne_of_adj h1.symm⟩ ⟨u₂, T.ne_of_adj h2.symm⟩
    have hu₂_in : u₂ ∈ branch T v u₁ :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, T.ne_of_adj h2.symm, T.ne_of_adj h1.symm, hreach⟩
    exact Finset.disjoint_left.mp (branch_disjoint hT h1 h2 hne12) hu₂_in (mem_branch_self h2)
  · intro hdeg1
    rw [← SimpleGraph.card_neighborFinset_eq_degree] at hdeg1
    obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hdeg1
    have hvu : T.Adj v u := (SimpleGraph.mem_neighborFinset T v u).mp (hu ▸ Finset.mem_singleton_self u)
    have hne : Nonempty {x : W | x ≠ v} := ⟨⟨u, T.ne_of_adj hvu.symm⟩⟩
    refine ⟨fun a b => ?_⟩
    have hto : ∀ z : {x : W | x ≠ v},
        (T.induce {x : W | x ≠ v}).Reachable ⟨u, T.ne_of_adj hvu.symm⟩ z := by
      intro ⟨z, hz⟩
      obtain ⟨w, hw, hzw⟩ := mem_branch_of_ne hT hz
      rw [hu, Finset.mem_singleton] at hw
      subst hw
      simp only [branch, Finset.mem_filter, Finset.mem_univ, true_and] at hzw
      obtain ⟨_, _, hr⟩ := hzw
      exact hr
    exact (hto a).symm.trans (hto b)

lemma delete_leaf_isTree {W : Type} [Fintype W] {T : SimpleGraph W} (hT : T.IsTree)
    (hW : 2 ≤ Fintype.card W) {v : W} (hv : T.degree v = 1) :
    (T.induce {x : W | x ≠ v}).IsTree :=
  ⟨(induce_ne_connected_iff hT hW v).mpr hv, isAcyclic_induce hT.isAcyclic _⟩

/-- Weight of a vertex `v` in a tree `T`: maximum cardinality of a branch at `v`. -/
noncomputable def weight {W : Type} [Fintype W] (T : SimpleGraph W) (v : W) : ℕ :=
  (T.neighborFinset v).sup (fun u => (branch T v u).card)

lemma branch_card_le_weight {W : Type} [Fintype W] {T : SimpleGraph W} {v u : W} (hvu : T.Adj v u) :
    (branch T v u).card ≤ weight T v :=
  Finset.le_sup (f := fun u => (branch T v u).card) ((SimpleGraph.mem_neighborFinset T v u).mpr hvu)

lemma exists_branch_card_eq_weight {W : Type} [Fintype W] {T : SimpleGraph W} (hT : T.IsTree)
    (hW : 2 ≤ Fintype.card W) (v : W) :
    ∃ u ∈ T.neighborFinset v, (branch T v u).card = weight T v := by
  have hne : (T.neighborFinset v).Nonempty := by
    have hpos : 0 < (Finset.univ.erase v).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]; omega
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
    obtain ⟨u, hu, _⟩ := mem_branch_of_ne hT (Finset.mem_erase.mp hx).1
    exact ⟨u, hu⟩
  obtain ⟨u, hu, hmax⟩ := Finset.exists_max_image (T.neighborFinset v) (fun w => (branch T v w).card) hne
  refine ⟨u, hu, le_antisymm (Finset.le_sup (f := fun w => (branch T v w).card) hu) ?_⟩
  exact Finset.sup_le fun w hw => hmax w hw

/-- Component sizes of `T - v` equal the multiset of branch sizes at `v`, hence are invariant under card iso. -/
noncomputable def compSizes {U : Type} [Fintype U] (F : SimpleGraph U) : Multiset ℕ :=
  (Finset.univ : Finset F.ConnectedComponent).val.map fun C =>
    (Finset.univ.filter fun x : U => F.connectedComponentMk x = C).card

lemma compSizes_of_iso {α β : Type} [Fintype α] [Fintype β]
    {F₁ : SimpleGraph α} {F₂ : SimpleGraph β} (φ : F₁ ≃g F₂) :
    compSizes F₁ = compSizes F₂ := by
  let e : F₁.ConnectedComponent ≃ F₂.ConnectedComponent :=
    { toFun := SimpleGraph.ConnectedComponent.map φ.toHom
      invFun := SimpleGraph.ConnectedComponent.map φ.symm.toHom
      left_inv := fun C => by
        induction C using SimpleGraph.ConnectedComponent.ind with
        | _ x => simp [SimpleGraph.ConnectedComponent.map_mk]
      right_inv := fun C => by
        induction C using SimpleGraph.ConnectedComponent.ind with
        | _ y => simp [SimpleGraph.ConnectedComponent.map_mk] }
  unfold compSizes
  have h1 : (Finset.univ : Finset F₂.ConnectedComponent).val =
      (Finset.univ : Finset F₁.ConnectedComponent).val.map e := by
    have hmap : (Finset.univ : Finset F₁.ConnectedComponent).map e.toEmbedding = Finset.univ := by
      ext C; simp
    rw [← hmap]; rfl
  rw [h1, Multiset.map_map]
  apply Multiset.map_congr rfl
  intro C _
  change (Finset.univ.filter fun x : α => F₁.connectedComponentMk x = C).card =
    (Finset.univ.filter fun y : β => F₂.connectedComponentMk y = e C).card
  apply Finset.card_bij (fun x _ => φ x)
  · intro x hx
    rw [Finset.mem_filter] at hx ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [← hx.2]
    rfl
  · intro x₁ _ x₂ _ h; exact φ.injective h
  · intro y hy
    rw [Finset.mem_filter] at hy
    refine ⟨φ.symm y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, φ.apply_symm_apply y⟩
    apply e.injective
    have hmap : e (F₁.connectedComponentMk (φ.symm y)) = F₂.connectedComponentMk (φ (φ.symm y)) := rfl
    rw [hmap, φ.apply_symm_apply, hy.2]

lemma branchSizes_eq_compSizes {W : Type} [Fintype W] {T : SimpleGraph W} (hT : T.IsTree) (v : W) :
    (T.neighborFinset v).val.map (fun u => (branch T v u).card) =
      compSizes (T.induce {y : W | y ≠ v}) := by
  let F := T.induce {y : W | y ≠ v}
  let f : {u : W // u ∈ T.neighborFinset v} → F.ConnectedComponent := fun u =>
    F.connectedComponentMk ⟨u.1, T.ne_of_adj ((SimpleGraph.mem_neighborFinset T v u.1).mp u.2).symm⟩
  have hf_bij : Function.Bijective f := by
    constructor
    · intro u₁ u₂ h
      have hr : F.Reachable
          ⟨u₁.1, T.ne_of_adj ((SimpleGraph.mem_neighborFinset T v u₁.1).mp u₁.2).symm⟩
          ⟨u₂.1, T.ne_of_adj ((SimpleGraph.mem_neighborFinset T v u₂.1).mp u₂.2).symm⟩ :=
        SimpleGraph.ConnectedComponent.exact h
      by_contra hne
      have hne' : u₁.1 ≠ u₂.1 := fun h' => hne (Subtype.ext h')
      have h1 := (SimpleGraph.mem_neighborFinset T v u₁.1).mp u₁.2
      have h2 := (SimpleGraph.mem_neighborFinset T v u₂.1).mp u₂.2
      have hu2_in : u₂.1 ∈ branch T v u₁.1 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, T.ne_of_adj h2.symm, T.ne_of_adj h1.symm, hr⟩
      exact Finset.disjoint_left.mp (branch_disjoint hT h1 h2 hne') hu2_in (mem_branch_self h2)
    · intro C
      induction C using SimpleGraph.ConnectedComponent.ind with
      | _ x =>
        obtain ⟨u, hu, hxu⟩ := mem_branch_of_ne hT x.2
        refine ⟨⟨u, hu⟩, ?_⟩
        simp only [branch, Finset.mem_filter, Finset.mem_univ, true_and] at hxu
        obtain ⟨_, _, hr⟩ := hxu
        exact SimpleGraph.ConnectedComponent.sound hr
  let e : {u : W // u ∈ T.neighborFinset v} ≃ F.ConnectedComponent := Equiv.ofBijective f hf_bij
  change (T.neighborFinset v).val.map (fun u => (branch T v u).card) = compSizes F
  unfold compSizes
  have hL : (T.neighborFinset v).val.map (fun u => (branch T v u).card) =
      (Finset.univ : Finset {u : W // u ∈ T.neighborFinset v}).val.map (fun u => (branch T v u.1).card) := by
    have hval : (Finset.univ : Finset {u : W // u ∈ T.neighborFinset v}).val.map Subtype.val =
        (T.neighborFinset v).val := Multiset.attach_map_val (T.neighborFinset v).val
    rw [← hval, Multiset.map_map]; rfl
  have hmap_equiv : ∀ {α β : Type} [Fintype α] {inst₁ : Fintype β}
      (e' : α ≃ β) (g : β → ℕ),
      (@Finset.univ β inst₁).val.map g = (Finset.univ : Finset α).val.map (fun a => g (e' a)) := by
    intro α β _ inst₁ e' g
    have hu : (Finset.univ : Finset α).map e'.toEmbedding = @Finset.univ β inst₁ := by ext y; simp
    rw [← hu, Finset.map_val, Multiset.map_map]; rfl
  rw [hL]
  symm
  refine (hmap_equiv e _).trans (Multiset.map_congr rfl fun u _ => ?_)
  symm
  change (branch T v u.1).card =
    (Finset.univ.filter fun x : {y : W | y ≠ v} => F.connectedComponentMk x = f u).card
  have hvu : T.Adj v u.1 := (SimpleGraph.mem_neighborFinset T v u.1).mp u.2
  apply Finset.card_bij (fun x hx => ⟨x, fun h => notMem_branch_self T v u.1 (h ▸ hx)⟩)
  · intro x hx
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    simp only [branch, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    obtain ⟨_, _, hr⟩ := hx
    exact SimpleGraph.ConnectedComponent.sound hr.symm
  · intro x₁ _ x₂ _ h
    exact congrArg Subtype.val h
  · intro x hx
    rw [Finset.mem_filter] at hx
    have hr := SimpleGraph.ConnectedComponent.exact hx.2.symm
    have hmem : x.1 ∈ branch T v u.1 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2, T.ne_of_adj hvu.symm, hr⟩
    exact ⟨x.1, hmem, Subtype.ext rfl⟩

lemma branchSizes_and_weight_of_card_iso {W : Type} [Fintype W]
    {G H : SimpleGraph W} (hG : G.IsTree) (hH : H.IsTree) {v w : W}
    (φ : (G.induce {y : W | y ≠ v}) ≃g (H.induce {y : W | y ≠ w})) :
    (G.neighborFinset v).val.map (fun u => (branch G v u).card) =
      (H.neighborFinset w).val.map (fun u => (branch H w u).card) ∧
    weight G v = weight H w := by
  have hbs : (G.neighborFinset v).val.map (fun u => (branch G v u).card) =
      (H.neighborFinset w).val.map (fun u => (branch H w u).card) := by
    rw [branchSizes_eq_compSizes hG v, branchSizes_eq_compSizes hH w]
    exact compSizes_of_iso φ
  refine ⟨hbs, ?_⟩
  have hsup_eq : ∀ (T : SimpleGraph W) (z : W) (k : ℕ),
      weight T z ≤ k ↔ ∀ s ∈ (T.neighborFinset z).val.map (fun u => (branch T z u).card), s ≤ k := by
    intro T z k
    unfold weight
    rw [Finset.sup_le_iff]
    constructor
    · intro h s hs
      obtain ⟨u, hu, rfl⟩ := Multiset.mem_map.mp hs
      exact h u hu
    · intro h u hu
      exact h _ (Multiset.mem_map_of_mem _ hu)
  exact le_antisymm
    ((hsup_eq G v (weight H w)).mpr fun s hs => (hsup_eq H w (weight H w)).mp le_rfl s (hbs ▸ hs))
    ((hsup_eq H w (weight G v)).mpr fun s hs => (hsup_eq G v (weight G v)).mp le_rfl s (hbs.symm ▸ hs))

/-- Jordan's Centroid Dichotomy Theorem for finite trees on `N ≥ 2` vertices. -/
theorem centroid_dichotomy {W : Type} [Fintype W] {T : SimpleGraph W}
    (hT : T.IsTree) (hW : 2 ≤ Fintype.card W) :
    (∃ c : W, 2 * weight T c < Fintype.card W ∧ ∀ x : W, x ≠ c → Fintype.card W < 2 * weight T x) ∨
    (∃ c₁ c₂ : W, T.Adj c₁ c₂ ∧
      2 * (branch T c₂ c₁).card = Fintype.card W ∧
      2 * (branch T c₁ c₂).card = Fintype.card W ∧
      weight T c₁ = (branch T c₁ c₂).card ∧
      weight T c₂ = (branch T c₂ c₁).card ∧
      ∀ x : W, x ≠ c₁ → x ≠ c₂ → Fintype.card W < 2 * weight T x) := by
  have hne : (Finset.univ : Finset W).Nonempty :=
    Finset.card_pos.mp (by rw [Finset.card_univ]; omega)
  obtain ⟨c, _, hc_min⟩ := Finset.exists_min_image Finset.univ (weight T) hne
  have hc_le : 2 * weight T c ≤ Fintype.card W := by
    by_contra hgt
    obtain ⟨u, hu, hu_eq⟩ := exists_branch_card_eq_weight hT hW c
    have hcu : T.Adj c u := (SimpleGraph.mem_neighborFinset T c u).mp hu
    have hwu_lt : weight T u < weight T c := by
      obtain ⟨w, hw, hw_eq⟩ := exists_branch_card_eq_weight hT hW u
      have huw : T.Adj u w := (SimpleGraph.mem_neighborFinset T u w).mp hw
      rw [← hw_eq]
      by_cases hwc : w = c
      · subst hwc
        have hadd := card_branch_add_symm hT hcu
        omega
      · have hsub := branch_subset_of_adj hT hcu huw hwc
        have hle := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (mem_branch_self hcu)] at hle
        have hpos : 0 < (branch T c u).card := Finset.card_pos.mpr ⟨u, mem_branch_self hcu⟩
        omega
    have := hc_min u (Finset.mem_univ u)
    omega
  -- Helper: if `x ∈ branch T a b` with `T.Adj a b` and `x ≠ b`, then `branch T b a ∪ {b}` sits inside a branch of `x`!
  have hfar : ∀ {a b x : W}, T.Adj a b → x ∈ branch T a b → x ≠ b →
      (branch T b a).card + 1 ≤ weight T x := by
    intro a b x hab hx hxb
    obtain ⟨p, hp, hbp⟩ := mem_branch_of_ne hT hxb.symm
    have hxp : T.Adj x p := (SimpleGraph.mem_neighborFinset T x p).mp hp
    have hsub : insert b (branch T b a) ⊆ branch T x p := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hza
      · exact hbp
      · -- `z ∈ branch T b a`, so `z` is reachable from `a` in `T - b`; walk avoids `x` since `x ∈ branch T a b`!
        have hdisj := (branch_edge_compl hT hab).1
        simp only [branch, Finset.mem_filter, Finset.mem_univ, true_and] at hza
        obtain ⟨hzb, hab', ⟨q⟩⟩ := hza
        have hlift : ∀ {r s : {y : W | y ≠ b}} (w : (T.induce {y : W | y ≠ b}).Walk r s),
            r.1 ∈ branch T b a → r.1 ∈ branch T x p → s.1 ∈ branch T x p := by
          intro r s w
          induction w with
          | nil => intro _ hr; exact hr
          | @cons r m s hrm w ih =>
            intro hr_a hr_p
            have hm_a : m.1 ∈ branch T b a := branch_closed hr_a hrm m.2
            have hm_ne_x : m.1 ≠ x := fun h => Finset.disjoint_left.mp hdisj (h ▸ hx) hm_a
            exact ih hm_a (branch_closed hr_p hrm hm_ne_x)
        have ha_ne_x : a ≠ x := fun h => notMem_branch_self T a b (h ▸ hx)
        have ha_in : a ∈ branch T x p := branch_closed hbp hab.symm ha_ne_x
        exact hlift q (mem_branch_self hab.symm) ha_in
    have hnot : b ∉ branch T b a := notMem_branch_self T b a
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hnot] at hcard
    exact le_trans hcard (branch_card_le_weight hxp)
  rcases lt_or_eq_of_le hc_le with hlt | heq
  · left
    refine ⟨c, hlt, fun x hxc => ?_⟩
    obtain ⟨u, hu, hxu⟩ := mem_branch_of_ne hT hxc
    have hcu : T.Adj c u := (SimpleGraph.mem_neighborFinset T c u).mp hu
    have hcu_le : (branch T c u).card ≤ weight T c := branch_card_le_weight hcu
    have hadd := card_branch_add_symm hT hcu
    by_cases hxu_eq : x = u
    · subst hxu_eq
      have := branch_card_le_weight hcu.symm
      omega
    · have := hfar hcu hxu hxu_eq
      omega
  · right
    obtain ⟨u, hu, hu_eq⟩ := exists_branch_card_eq_weight hT hW c
    have hcu : T.Adj c u := (SimpleGraph.mem_neighborFinset T c u).mp hu
    have hadd := card_branch_add_symm hT hcu
    have hcu_half : 2 * (branch T c u).card = Fintype.card W := by omega
    have huc_half : 2 * (branch T u c).card = Fintype.card W := by omega
    have hwu_eq : weight T u = (branch T u c).card := by
      apply le_antisymm
      · unfold weight
        apply Finset.sup_le
        intro w hw
        have huw : T.Adj u w := (SimpleGraph.mem_neighborFinset T u w).mp hw
        by_cases hwc : w = c
        · subst hwc; exact le_rfl
        · have hsub := branch_subset_of_adj hT hcu huw hwc
          have hle := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem (mem_branch_self hcu)] at hle
          omega
      · exact branch_card_le_weight hcu.symm
    refine ⟨c, u, hcu, huc_half, hcu_half, hu_eq.symm, hwu_eq, fun x hxc hxu => ?_⟩
    obtain ⟨_, hunion⟩ := branch_edge_compl hT hcu
    have hx_in : x ∈ branch T c u ∪ branch T u c := hunion ▸ Finset.mem_univ x
    rcases Finset.mem_union.mp hx_in with h1 | h2
    · have := hfar hcu h1 hxu; omega
    · have := hfar hcu.symm h2 hxc; omega

end TreeBasics
end Kelly

/-! ### Section 4: The `toCTree` Bridge (Isomorphism Soundness, Completeness, Paths) -/

namespace Kelly

section ToCTreeBridge
open Classical

lemma card_coe_finset {W : Type} [Fintype W] (s : Finset W) :
    Fintype.card (s : Set W) = s.card := by
  simp

lemma card_branch_lt {W : Type} [Fintype W] (T : SimpleGraph W) (r u : W) :
    Fintype.card (branch T r u : Set W) < Fintype.card W := by
  rw [card_coe_finset]
  have hsub : insert r (branch T r u) ⊆ Finset.univ := Finset.subset_univ _
  have hle := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem (notMem_branch_self T r u), Finset.card_univ] at hle
  omega

/-- Canonical `CTree` encoding of a finite rooted tree `(T, r)`. -/
noncomputable def toCTree {W : Type} [Fintype W] (T : SimpleGraph W) (hT : T.IsTree) (r : W) : CTree :=
  mkNode ((T.neighborFinset r).attach.val.map fun u =>
    toCTree (T.induce (branch T r u.1 : Set W))
      (branch_isTree hT ((SimpleGraph.mem_neighborFinset T r u.1).mp u.2))
      ⟨u.1, mem_branch_self ((SimpleGraph.mem_neighborFinset T r u.1).mp u.2)⟩)
termination_by Fintype.card W
decreasing_by
  exact card_branch_lt T r u.1

lemma children_toCTree {W : Type} [Fintype W] (T : SimpleGraph W) (hT : T.IsTree) (r : W) :
    children (toCTree T hT r) =
      (T.neighborFinset r).attach.val.map fun u =>
        toCTree (T.induce (branch T r u.1 : Set W))
          (branch_isTree hT ((SimpleGraph.mem_neighborFinset T r u.1).mp u.2))
          ⟨u.1, mem_branch_self ((SimpleGraph.mem_neighborFinset T r u.1).mp u.2)⟩ := by
  rw [toCTree, children_mkNode]

lemma toCTree_isCanon : ∀ (n : ℕ) {W : Type} [Fintype W], Fintype.card W = n →
    ∀ (T : SimpleGraph W) (hT : T.IsTree) (r : W), (toCTree T hT r).IsCanon := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro W _ hW T hT r
    rw [toCTree]
    apply isCanon_mkNode
    intro c hc
    obtain ⟨u, _, rfl⟩ := Multiset.mem_map.mp hc
    have hlt : Fintype.card (branch T r u.1 : Set W) < n := hW ▸ card_branch_lt T r u.1
    exact ih _ hlt rfl _ _ _

lemma toCTree_isCanon' {W : Type} [Fintype W] (T : SimpleGraph W) (hT : T.IsTree) (r : W) :
    (toCTree T hT r).IsCanon :=
  toCTree_isCanon (Fintype.card W) rfl T hT r

lemma toCTree_size : ∀ (n : ℕ) {W : Type} [Fintype W], Fintype.card W = n →
    ∀ (T : SimpleGraph W) (hT : T.IsTree) (r : W), (toCTree T hT r).size = Fintype.card W := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro W _ hW T hT r
    rw [size_eq_children, children_toCTree, Multiset.map_map]
    have hmap : ((T.neighborFinset r).attach.val.map (CTree.size ∘ fun u =>
        toCTree (T.induce (branch T r u.1 : Set W))
          (branch_isTree hT ((SimpleGraph.mem_neighborFinset T r u.1).mp u.2))
          ⟨u.1, mem_branch_self ((SimpleGraph.mem_neighborFinset T r u.1).mp u.2)⟩)) =
        (T.neighborFinset r).val.map (fun u => (branch T r u).card) := by
      have h1 : (T.neighborFinset r).attach.val.map (CTree.size ∘ fun u =>
          toCTree (T.induce (branch T r u.1 : Set W))
            (branch_isTree hT ((SimpleGraph.mem_neighborFinset T r u.1).mp u.2))
            ⟨u.1, mem_branch_self ((SimpleGraph.mem_neighborFinset T r u.1).mp u.2)⟩) =
          (T.neighborFinset r).attach.val.map (fun u => (branch T r u.1).card) := by
        apply Multiset.map_congr rfl
        intro u _
        change (toCTree _ _ _).size = (branch T r u.1).card
        have hlt : Fintype.card (branch T r u.1 : Set W) < n := hW ▸ card_branch_lt T r u.1
        rw [ih _ hlt rfl, card_coe_finset]
      rw [h1]
      have hval : (T.neighborFinset r).attach.val.map Subtype.val = (T.neighborFinset r).val :=
        Multiset.attach_map_val (T.neighborFinset r).val
      rw [← hval, Multiset.map_map]; rfl
    rw [hmap]
    have hsum : ((T.neighborFinset r).val.map (fun u => (branch T r u).card)).sum =
        ∑ u ∈ T.neighborFinset r, (branch T r u).card := rfl
    rw [hsum, sum_branch_card hT r]
    have hpos : 1 ≤ Fintype.card W := Fintype.card_pos_iff.mpr ⟨r⟩
    omega

lemma toCTree_size' {W : Type} [Fintype W] (T : SimpleGraph W) (hT : T.IsTree) (r : W) :
    (toCTree T hT r).size = Fintype.card W :=
  toCTree_size (Fintype.card W) rfl T hT r

lemma toCTree_rootDeg {W : Type} [Fintype W] (T : SimpleGraph W) (hT : T.IsTree) (r : W) :
    (toCTree T hT r).rootDeg = T.degree r := by
  rw [CTree.rootDeg, children_toCTree, Multiset.card_map]
  change (T.neighborFinset r).attach.card = T.degree r
  rw [Finset.card_attach, SimpleGraph.card_neighborFinset_eq_degree]

lemma toCTree_children_sizes {W : Type} [Fintype W] (T : SimpleGraph W) (hT : T.IsTree) (r : W) :
    (children (toCTree T hT r)).map CTree.size =
      (T.neighborFinset r).val.map (fun u => (branch T r u).card) := by
  rw [children_toCTree, Multiset.map_map]
  have h1 : (T.neighborFinset r).attach.val.map (CTree.size ∘ fun u =>
      toCTree (T.induce (branch T r u.1 : Set W))
        (branch_isTree hT ((SimpleGraph.mem_neighborFinset T r u.1).mp u.2))
        ⟨u.1, mem_branch_self ((SimpleGraph.mem_neighborFinset T r u.1).mp u.2)⟩) =
      (T.neighborFinset r).attach.val.map (fun u => (branch T r u.1).card) := by
    apply Multiset.map_congr rfl
    intro u _
    change (toCTree _ _ _).size = (branch T r u.1).card
    rw [toCTree_size', card_coe_finset]
  rw [h1]
  have hval : (T.neighborFinset r).attach.val.map Subtype.val = (T.neighborFinset r).val :=
    Multiset.attach_map_val (T.neighborFinset r).val
  rw [← hval, Multiset.map_map]; rfl

lemma branch_map_iso {α β : Type} [Fintype α] [Fintype β]
    {T₁ : SimpleGraph α} {T₂ : SimpleGraph β} (φ : T₁ ≃g T₂) (r u : α) :
    (branch T₁ r u).image φ = branch T₂ (φ r) (φ u) := by
  ext y
  simp only [Finset.mem_image, branch, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨x, ⟨hxr, hur, ⟨w⟩⟩, rfl⟩
    have hxr' : φ x ≠ φ r := fun h => hxr (φ.injective h)
    have hur' : φ u ≠ φ r := fun h => hur (φ.injective h)
    refine ⟨hxr', hur', ?_⟩
    let emb : (T₁.induce {z : α | z ≠ r}) →g (T₂.induce {z : β | z ≠ φ r}) :=
      ⟨fun z => ⟨φ z.1, fun h => z.2 (φ.injective h)⟩, fun h => φ.map_rel_iff.mpr h⟩
    exact ⟨w.map emb⟩
  · rintro ⟨hyr, hur, ⟨w⟩⟩
    have hxr : φ.symm y ≠ r := fun h => hyr (by rw [← h, φ.apply_symm_apply])
    have hur' : u ≠ r := fun h => hur (by rw [h])
    refine ⟨φ.symm y, ⟨hxr, hur', ?_⟩, φ.apply_symm_apply y⟩
    let emb : (T₂.induce {z : β | z ≠ φ r}) →g (T₁.induce {z : α | z ≠ r}) :=
      ⟨fun z => ⟨φ.symm z.1, fun h => z.2 (by have := congrArg φ h; simpa using this)⟩,
       fun h => φ.symm.map_rel_iff.mpr h⟩
    have w' := w.map emb
    have h1 : emb ⟨φ u, hur⟩ = ⟨u, hur'⟩ := Subtype.ext (φ.symm_apply_apply u)
    have h2 : emb ⟨y, hyr⟩ = ⟨φ.symm y, hxr⟩ := rfl
    rw [h1, h2] at w'
    exact ⟨w'⟩

lemma toCTree_of_iso : ∀ (n : ℕ) {α β : Type} [Fintype α] [Fintype β], Fintype.card α = n →
    ∀ {T₁ : SimpleGraph α} {T₂ : SimpleGraph β} (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree)
      (φ : T₁ ≃g T₂) (r : α),
      toCTree T₁ hT₁ r = toCTree T₂ hT₂ (φ r) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro α β _ _ hα T₁ T₂ hT₁ hT₂ φ r
    rw [toCTree, toCTree]
    congr 1
    let e : {u : α // u ∈ T₁.neighborFinset r} ≃ {v : β // v ∈ T₂.neighborFinset (φ r)} :=
      { toFun := fun u => ⟨φ u.1, (SimpleGraph.mem_neighborFinset T₂ (φ r) (φ u.1)).mpr
          (φ.map_rel_iff.mpr ((SimpleGraph.mem_neighborFinset T₁ r u.1).mp u.2))⟩
        invFun := fun v => ⟨φ.symm v.1, (SimpleGraph.mem_neighborFinset T₁ r (φ.symm v.1)).mpr
          (by have := (SimpleGraph.mem_neighborFinset T₂ (φ r) v.1).mp v.2
              have := φ.symm.map_rel_iff.mpr this
              simpa using this)⟩
        left_inv := fun u => Subtype.ext (φ.symm_apply_apply u.1)
        right_inv := fun v => Subtype.ext (φ.apply_symm_apply v.1) }
    have hR : (T₂.neighborFinset (φ r)).attach.val = (T₁.neighborFinset r).attach.val.map e := by
      have hu : (T₁.neighborFinset r).attach.map e.toEmbedding = (T₂.neighborFinset (φ r)).attach := by
        ext v
        simp only [Finset.mem_map, Finset.mem_attach, true_and, iff_true, Equiv.coe_toEmbedding]
        exact ⟨e.symm v, e.apply_symm_apply v⟩
      rw [← hu, Finset.map_val]; rfl
    rw [hR, Multiset.map_map]
    apply Multiset.map_congr rfl
    intro u _
    have hru : T₁.Adj r u.1 := (SimpleGraph.mem_neighborFinset T₁ r u.1).mp u.2
    have hru2 : T₂.Adj (φ r) (φ u.1) := φ.map_rel_iff.mpr hru
    have himg := branch_map_iso φ r u.1
    let ψ : (T₁.induce (branch T₁ r u.1 : Set α)) ≃g (T₂.induce (branch T₂ (φ r) (φ u.1) : Set β)) :=
      { toFun := fun x => ⟨φ x.1, by rw [← himg]; exact Finset.mem_image_of_mem φ x.2⟩
        invFun := fun y => ⟨φ.symm y.1, by
          have hy : y.1 ∈ (branch T₁ r u.1).image φ := himg.symm ▸ y.2
          obtain ⟨x, hx, hxy⟩ := Finset.mem_image.mp hy
          rw [← hxy, φ.symm_apply_apply]; exact hx⟩
        left_inv := fun x => Subtype.ext (φ.symm_apply_apply x.1)
        right_inv := fun y => Subtype.ext (φ.apply_symm_apply y.1)
        map_rel_iff' := by
          intro a b
          exact φ.map_rel_iff }
    have hlt : Fintype.card (branch T₁ r u.1 : Set α) < n := hα ▸ card_branch_lt T₁ r u.1
    exact ih _ hlt rfl (branch_isTree hT₁ hru) (branch_isTree hT₂ hru2) ψ ⟨u.1, mem_branch_self hru⟩

lemma toCTree_of_iso' {α β : Type} [Fintype α] [Fintype β]
    {T₁ : SimpleGraph α} {T₂ : SimpleGraph β} (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree)
    (φ : T₁ ≃g T₂) (r : α) :
    toCTree T₁ hT₁ r = toCTree T₂ hT₂ (φ r) :=
  toCTree_of_iso (Fintype.card α) rfl hT₁ hT₂ φ r

private lemma equiv_of_map_val_eq {α β γ : Type} [DecidableEq γ] :
    ∀ (k : ℕ) (A : Finset α) (B : Finset β) (f : α → γ) (g : β → γ),
      A.card = k → A.val.map f = B.val.map g →
      ∃ e : {a // a ∈ A} ≃ {b // b ∈ B}, ∀ a, f a.1 = g (e a).1
  | 0, A, B, f, g, hA0, hmap => by
    have hAe : A = ∅ := Finset.card_eq_zero.mp hA0
    have hBe : B = ∅ := by
      have hc := congrArg Multiset.card hmap
      simp only [Multiset.card_map] at hc
      exact Finset.card_eq_zero.mp (by change A.card = B.card at hc; omega)
    subst hAe hBe
    exact ⟨⟨fun a => absurd a.2 (Finset.notMem_empty _),
            fun b => absurd b.2 (Finset.notMem_empty _),
            fun a => absurd a.2 (Finset.notMem_empty _),
            fun b => absurd b.2 (Finset.notMem_empty _)⟩,
           fun a => absurd a.2 (Finset.notMem_empty _)⟩
  | k + 1, A, B, f, g, hAk, hmap => by
    obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
    have hfa₀ : f a₀ ∈ B.val.map g := by
      rw [← hmap]; exact Multiset.mem_map_of_mem f ha₀
    obtain ⟨b₀, hb₀, hgb₀⟩ := Multiset.mem_map.mp hfa₀
    have hA_split : A.val = a₀ ::ₘ (A.erase a₀).val := (Multiset.cons_erase ha₀).symm
    have hB_split : B.val = b₀ ::ₘ (B.erase b₀).val := (Multiset.cons_erase hb₀).symm
    have hmap' : (A.erase a₀).val.map f = (B.erase b₀).val.map g := by
      rw [hA_split, hB_split, Multiset.map_cons, Multiset.map_cons, hgb₀] at hmap
      exact (Multiset.cons_inj_right (f a₀)).mp hmap
    have hA'c : (A.erase a₀).card = k := by rw [Finset.card_erase_of_mem ha₀]; omega
    obtain ⟨e', he'⟩ := equiv_of_map_val_eq k (A.erase a₀) (B.erase b₀) f g hA'c hmap'
    let toF : {a // a ∈ A} → {b // b ∈ B} := fun a =>
      if h : a.1 = a₀ then ⟨b₀, hb₀⟩
      else let y := e' ⟨a.1, Finset.mem_erase.mpr ⟨h, a.2⟩⟩; ⟨y.1, Finset.mem_of_mem_erase y.2⟩
    let invF : {b // b ∈ B} → {a // a ∈ A} := fun b =>
      if h : b.1 = b₀ then ⟨a₀, ha₀⟩
      else let x := e'.symm ⟨b.1, Finset.mem_erase.mpr ⟨h, b.2⟩⟩; ⟨x.1, Finset.mem_of_mem_erase x.2⟩
    let e : {a // a ∈ A} ≃ {b // b ∈ B} :=
      { toFun := toF
        invFun := invF
        left_inv := fun a => by
          by_cases h : a.1 = a₀
          · have h1 : toF a = ⟨b₀, hb₀⟩ := dif_pos h
            rw [h1]
            have h2 : invF ⟨b₀, hb₀⟩ = ⟨a₀, ha₀⟩ := dif_pos rfl
            rw [h2]; exact Subtype.ext h.symm
          · let a' : {x // x ∈ A.erase a₀} := ⟨a.1, Finset.mem_erase.mpr ⟨h, a.2⟩⟩
            have h1 : toF a = ⟨(e' a').1, Finset.mem_of_mem_erase (e' a').2⟩ := dif_neg h
            rw [h1]
            have hne : (e' a').1 ≠ b₀ := (Finset.mem_erase.mp (e' a').2).1
            have h2 : invF ⟨(e' a').1, Finset.mem_of_mem_erase (e' a').2⟩ =
                ⟨(e'.symm ⟨(e' a').1, Finset.mem_erase.mpr ⟨hne, Finset.mem_of_mem_erase (e' a').2⟩⟩).1,
                 Finset.mem_of_mem_erase (e'.symm ⟨(e' a').1, Finset.mem_erase.mpr ⟨hne, Finset.mem_of_mem_erase (e' a').2⟩⟩).2⟩ := dif_neg hne
            rw [h2]
            have hsub : (⟨(e' a').1, Finset.mem_erase.mpr ⟨hne, Finset.mem_of_mem_erase (e' a').2⟩⟩ :
                {b // b ∈ B.erase b₀}) = e' a' := Subtype.ext rfl
            apply Subtype.ext
            change (e'.symm _).1 = a.1
            rw [hsub, e'.symm_apply_apply]
        right_inv := fun b => by
          by_cases h : b.1 = b₀
          · have h1 : invF b = ⟨a₀, ha₀⟩ := dif_pos h
            rw [h1]
            have h2 : toF ⟨a₀, ha₀⟩ = ⟨b₀, hb₀⟩ := dif_pos rfl
            rw [h2]; exact Subtype.ext h.symm
          · let b' : {y // y ∈ B.erase b₀} := ⟨b.1, Finset.mem_erase.mpr ⟨h, b.2⟩⟩
            have h1 : invF b = ⟨(e'.symm b').1, Finset.mem_of_mem_erase (e'.symm b').2⟩ := dif_neg h
            rw [h1]
            have hne : (e'.symm b').1 ≠ a₀ := (Finset.mem_erase.mp (e'.symm b').2).1
            have h2 : toF ⟨(e'.symm b').1, Finset.mem_of_mem_erase (e'.symm b').2⟩ =
                ⟨(e' ⟨(e'.symm b').1, Finset.mem_erase.mpr ⟨hne, Finset.mem_of_mem_erase (e'.symm b').2⟩⟩).1,
                 Finset.mem_of_mem_erase (e' ⟨(e'.symm b').1, Finset.mem_erase.mpr ⟨hne, Finset.mem_of_mem_erase (e'.symm b').2⟩⟩).2⟩ := dif_neg hne
            rw [h2]
            have hsub : (⟨(e'.symm b').1, Finset.mem_erase.mpr ⟨hne, Finset.mem_of_mem_erase (e'.symm b').2⟩⟩ :
                {a // a ∈ A.erase a₀}) = e'.symm b' := Subtype.ext rfl
            apply Subtype.ext
            change (e' _).1 = b.1
            rw [hsub, e'.apply_symm_apply] }
    refine ⟨e, fun a => ?_⟩
    by_cases h : a.1 = a₀
    · change f a.1 = g (toF a).1
      dsimp only [toF]; rw [dif_pos h, h, hgb₀]
    · change f a.1 = g (toF a).1
      dsimp only [toF]; rw [dif_neg h]
      exact he' ⟨a.1, Finset.mem_erase.mpr ⟨h, a.2⟩⟩

lemma iso_of_toCTree_eq : ∀ (n : ℕ) {α β : Type} [Fintype α] [Fintype β], Fintype.card α = n →
    ∀ {T₁ : SimpleGraph α} {T₂ : SimpleGraph β} (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree)
      (r₁ : α) (r₂ : β),
      toCTree T₁ hT₁ r₁ = toCTree T₂ hT₂ r₂ →
      ∃ φ : T₁ ≃g T₂, φ r₁ = r₂ := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro α β _ _ hα T₁ T₂ hT₁ hT₂ r₁ r₂ heq
    have hch := congrArg children heq
    rw [children_toCTree, children_toCTree] at hch
    -- Match `T₁.neighborFinset r₁` and `T₂.neighborFinset r₂` with equal branch `toCTree`s!
    let f : {u : α // u ∈ T₁.neighborFinset r₁} → CTree := fun u =>
      toCTree (T₁.induce (branch T₁ r₁ u.1 : Set α))
        (branch_isTree hT₁ ((SimpleGraph.mem_neighborFinset T₁ r₁ u.1).mp u.2))
        ⟨u.1, mem_branch_self ((SimpleGraph.mem_neighborFinset T₁ r₁ u.1).mp u.2)⟩
    let g : {v : β // v ∈ T₂.neighborFinset r₂} → CTree := fun v =>
      toCTree (T₂.induce (branch T₂ r₂ v.1 : Set β))
        (branch_isTree hT₂ ((SimpleGraph.mem_neighborFinset T₂ r₂ v.1).mp v.2))
        ⟨v.1, mem_branch_self ((SimpleGraph.mem_neighborFinset T₂ r₂ v.1).mp v.2)⟩
    have hmap : (Finset.univ : Finset {u : α // u ∈ T₁.neighborFinset r₁}).val.map f =
        (Finset.univ : Finset {v : β // v ∈ T₂.neighborFinset r₂}).val.map g := hch
    obtain ⟨e₀, he₀⟩ := equiv_of_map_val_eq _ Finset.univ Finset.univ f g rfl hmap
    let e : {u : α // u ∈ T₁.neighborFinset r₁} ≃ {v : β // v ∈ T₂.neighborFinset r₂} :=
      { toFun := fun u => (e₀ ⟨u, Finset.mem_univ u⟩).1
        invFun := fun v => (e₀.symm ⟨v, Finset.mem_univ v⟩).1
        left_inv := fun u => by
          have := e₀.symm_apply_apply ⟨u, Finset.mem_univ u⟩
          exact congrArg Subtype.val this
        right_inv := fun v => by
          have := e₀.apply_symm_apply ⟨v, Finset.mem_univ v⟩
          exact congrArg Subtype.val this }
    have he_eq : ∀ u, f u = g (e u) := fun u => he₀ ⟨u, Finset.mem_univ u⟩
    have hbranch_iso : ∀ u : {u : α // u ∈ T₁.neighborFinset r₁},
        ∃ φ : (T₁.induce (branch T₁ r₁ u.1 : Set α)) ≃g
              (T₂.induce (branch T₂ r₂ (e u).1 : Set β)),
          (φ ⟨u.1, mem_branch_self ((SimpleGraph.mem_neighborFinset T₁ r₁ u.1).mp u.2)⟩).1 = (e u).1 := by
      intro u
      have hlt : Fintype.card (branch T₁ r₁ u.1 : Set α) < n := hα ▸ card_branch_lt T₁ r₁ u.1
      obtain ⟨φ, hφ⟩ := ih _ hlt rfl _ _ _ _ (he_eq u)
      exact ⟨φ, congrArg Subtype.val hφ⟩
    choose φ hφ using hbranch_iso
    -- Helper: unique neighbor of `r₁` whose branch contains `x ≠ r₁`
    have hex1 : ∀ x : α, x ≠ r₁ → ∃ u : {u : α // u ∈ T₁.neighborFinset r₁}, x ∈ branch T₁ r₁ u.1 := by
      intro x hx
      obtain ⟨u, hu, hxu⟩ := mem_branch_of_ne hT₁ hx
      exact ⟨⟨u, hu⟩, hxu⟩
    have huniq1 : ∀ {x : α} {u₁ u₂ : {u : α // u ∈ T₁.neighborFinset r₁}},
        x ∈ branch T₁ r₁ u₁.1 → x ∈ branch T₁ r₁ u₂.1 → u₁ = u₂ := by
      intro x u₁ u₂ h1 h2
      by_contra hne
      have hne' : u₁.1 ≠ u₂.1 := fun h => hne (Subtype.ext h)
      exact Finset.disjoint_left.mp
        (branch_disjoint hT₁ ((SimpleGraph.mem_neighborFinset T₁ r₁ u₁.1).mp u₁.2)
          ((SimpleGraph.mem_neighborFinset T₁ r₁ u₂.1).mp u₂.2) hne') h1 h2
    have hex2 : ∀ y : β, y ≠ r₂ → ∃ v : {v : β // v ∈ T₂.neighborFinset r₂}, y ∈ branch T₂ r₂ v.1 := by
      intro y hy
      obtain ⟨v, hv, hyv⟩ := mem_branch_of_ne hT₂ hy
      exact ⟨⟨v, hv⟩, hyv⟩
    have huniq2 : ∀ {y : β} {v₁ v₂ : {v : β // v ∈ T₂.neighborFinset r₂}},
        y ∈ branch T₂ r₂ v₁.1 → y ∈ branch T₂ r₂ v₂.1 → v₁ = v₂ := by
      intro y v₁ v₂ h1 h2
      by_contra hne
      have hne' : v₁.1 ≠ v₂.1 := fun h => hne (Subtype.ext h)
      exact Finset.disjoint_left.mp
        (branch_disjoint hT₂ ((SimpleGraph.mem_neighborFinset T₂ r₂ v₁.1).mp v₁.2)
          ((SimpleGraph.mem_neighborFinset T₂ r₂ v₂.1).mp v₂.2) hne') h1 h2
    let toF : α → β := fun x =>
      if hx : x = r₁ then r₂
      else
        let u := Classical.choose (hex1 x hx)
        (φ u ⟨x, Classical.choose_spec (hex1 x hx)⟩).1
    let invF : β → α := fun y =>
      if hy : y = r₂ then r₁
      else
        let v := Classical.choose (hex2 y hy)
        ((φ (e.symm v)).symm ⟨y, by
          have hv := Classical.choose_spec (hex2 y hy)
          rwa [e.apply_symm_apply]⟩).1
    have toF_eq : ∀ (u : {u : α // u ∈ T₁.neighborFinset r₁}) (x : α) (hx : x ∈ branch T₁ r₁ u.1),
        toF x = (φ u ⟨x, hx⟩).1 := by
      intro u x hx
      have hxr : x ≠ r₁ := fun h => notMem_branch_self T₁ r₁ u.1 (h ▸ hx)
      dsimp only [toF]
      rw [dif_neg hxr]
      have hu_eq : Classical.choose (hex1 x hxr) = u :=
        huniq1 (Classical.choose_spec (hex1 x hxr)) hx
      have hpf : ∀ (u' : {u : α // u ∈ T₁.neighborFinset r₁}) (h' : x ∈ branch T₁ r₁ u'.1),
          u' = u → (φ u' ⟨x, h'⟩).1 = (φ u ⟨x, hx⟩).1 := by
        rintro u' h' rfl; rfl
      exact hpf _ _ hu_eq
    have invF_eq : ∀ (u : {u : α // u ∈ T₁.neighborFinset r₁}) (y : β) (hy : y ∈ branch T₂ r₂ (e u).1),
        invF y = ((φ u).symm ⟨y, hy⟩).1 := by
      intro u y hy
      have hyr : y ≠ r₂ := fun h => notMem_branch_self T₂ r₂ (e u).1 (h ▸ hy)
      dsimp only [invF]
      rw [dif_neg hyr]
      have hv_eq : Classical.choose (hex2 y hyr) = e u :=
        huniq2 (Classical.choose_spec (hex2 y hyr)) hy
      have hpf : ∀ (v' : {v : β // v ∈ T₂.neighborFinset r₂})
          (h' : y ∈ branch T₂ r₂ (e (e.symm v')).1),
          v' = e u → ((φ (e.symm v')).symm ⟨y, h'⟩).1 = ((φ u).symm ⟨y, hy⟩).1 := by
        rintro v' h' rfl
        have hpf2 : ∀ (u' : {u : α // u ∈ T₁.neighborFinset r₁}) (h'' : y ∈ branch T₂ r₂ (e u').1),
            u' = u → ((φ u').symm ⟨y, h''⟩).1 = ((φ u).symm ⟨y, hy⟩).1 := by
          rintro u' h'' rfl; rfl
        exact hpf2 _ _ (e.symm_apply_apply u)
      exact hpf _ _ hv_eq
    have hleft : Function.LeftInverse invF toF := by
      intro x
      by_cases hx : x = r₁
      · subst hx; simp [toF, invF]
      · obtain ⟨u, hxu⟩ := hex1 x hx
        rw [toF_eq u x hxu, invF_eq u _ (φ u ⟨x, hxu⟩).2]
        simp
    have hright : Function.RightInverse invF toF := by
      intro y
      by_cases hy : y = r₂
      · subst hy; simp [toF, invF]
      · obtain ⟨v, hyv⟩ := hex2 y hy
        let u := e.symm v
        have hyv' : y ∈ branch T₂ r₂ (e u).1 := by simpa [u] using hyv
        rw [invF_eq u y hyv', toF_eq u _ ((φ u).symm ⟨y, hyv'⟩).2]
        simp
    refine ⟨⟨⟨toF, invF, hleft, hright⟩, ?_⟩, dif_pos rfl⟩
    intro a b
    show T₂.Adj (toF a) (toF b) ↔ T₁.Adj a b
    by_cases ha : a = r₁ <;> by_cases hb : b = r₁
    · subst a; subst b; simp [toF]
    · subst a
      obtain ⟨u, hbu⟩ := hex1 b hb
      rw [show toF r₁ = r₂ from dif_pos rfl, toF_eq u b hbu]
      constructor
      · intro hadj
        have hfb_mem : (φ u ⟨b, hbu⟩).1 ∈ branch T₂ r₂ (e u).1 := (φ u ⟨b, hbu⟩).2
        have hfb_self : (φ u ⟨b, hbu⟩).1 ∈ branch T₂ r₂ (φ u ⟨b, hbu⟩).1 := mem_branch_self hadj
        have hv_eq : (⟨(φ u ⟨b, hbu⟩).1, (SimpleGraph.mem_neighborFinset T₂ r₂ _).mpr hadj⟩ :
            {v : β // v ∈ T₂.neighborFinset r₂}) = e u := huniq2 hfb_self hfb_mem
        have hfeq : (φ u ⟨b, hbu⟩).1 = (e u).1 := congrArg Subtype.val hv_eq
        have hbu_eq : (⟨b, hbu⟩ : (branch T₁ r₁ u.1 : Set α)) =
            ⟨u.1, mem_branch_self ((SimpleGraph.mem_neighborFinset T₁ r₁ u.1).mp u.2)⟩ :=
          (φ u).injective (Subtype.ext (hfeq.trans (hφ u).symm))
        have hbu' : b = u.1 := congrArg Subtype.val hbu_eq
        rw [hbu']
        exact (SimpleGraph.mem_neighborFinset T₁ r₁ u.1).mp u.2
      · intro hadj
        have hbu_self : b ∈ branch T₁ r₁ b := mem_branch_self hadj
        have hu_eq : u = ⟨b, (SimpleGraph.mem_neighborFinset T₁ r₁ b).mpr hadj⟩ :=
          huniq1 hbu hbu_self
        have hb_eq : b = u.1 := (congrArg Subtype.val hu_eq).symm
        have harg : (⟨b, hbu⟩ : (branch T₁ r₁ u.1 : Set α)) =
            ⟨u.1, mem_branch_self ((SimpleGraph.mem_neighborFinset T₁ r₁ u.1).mp u.2)⟩ :=
          Subtype.ext hb_eq
        rw [harg, hφ u]
        exact (SimpleGraph.mem_neighborFinset T₂ r₂ (e u).1).mp (e u).2
    · subst b
      obtain ⟨u, hau⟩ := hex1 a ha
      rw [show toF r₁ = r₂ from dif_pos rfl, toF_eq u a hau, T₂.adj_comm, T₁.adj_comm]
      constructor
      · intro hadj
        have hfa_mem : (φ u ⟨a, hau⟩).1 ∈ branch T₂ r₂ (e u).1 := (φ u ⟨a, hau⟩).2
        have hfa_self : (φ u ⟨a, hau⟩).1 ∈ branch T₂ r₂ (φ u ⟨a, hau⟩).1 := mem_branch_self hadj
        have hv_eq : (⟨(φ u ⟨a, hau⟩).1, (SimpleGraph.mem_neighborFinset T₂ r₂ _).mpr hadj⟩ :
            {v : β // v ∈ T₂.neighborFinset r₂}) = e u := huniq2 hfa_self hfa_mem
        have hfeq : (φ u ⟨a, hau⟩).1 = (e u).1 := congrArg Subtype.val hv_eq
        have hau_eq : (⟨a, hau⟩ : (branch T₁ r₁ u.1 : Set α)) =
            ⟨u.1, mem_branch_self ((SimpleGraph.mem_neighborFinset T₁ r₁ u.1).mp u.2)⟩ :=
          (φ u).injective (Subtype.ext (hfeq.trans (hφ u).symm))
        have hau' : a = u.1 := congrArg Subtype.val hau_eq
        rw [hau']
        exact (SimpleGraph.mem_neighborFinset T₁ r₁ u.1).mp u.2
      · intro hadj
        have hau_self : a ∈ branch T₁ r₁ a := mem_branch_self hadj
        have hu_eq : u = ⟨a, (SimpleGraph.mem_neighborFinset T₁ r₁ a).mpr hadj⟩ :=
          huniq1 hau hau_self
        have ha_eq : a = u.1 := (congrArg Subtype.val hu_eq).symm
        have harg : (⟨a, hau⟩ : (branch T₁ r₁ u.1 : Set α)) =
            ⟨u.1, mem_branch_self ((SimpleGraph.mem_neighborFinset T₁ r₁ u.1).mp u.2)⟩ :=
          Subtype.ext ha_eq
        rw [harg, hφ u]
        exact (SimpleGraph.mem_neighborFinset T₂ r₂ (e u).1).mp (e u).2
    · obtain ⟨u₁, hau₁⟩ := hex1 a ha
      obtain ⟨u₂, hbu₂⟩ := hex1 b hb
      rw [toF_eq u₁ a hau₁, toF_eq u₂ b hbu₂]
      by_cases hu : u₁ = u₂
      · subst hu
        exact (φ u₁).map_rel_iff (a := ⟨a, hau₁⟩) (b := ⟨b, hbu₂⟩)
      · constructor
        · intro hadj
          exfalso
          have hfa : (φ u₁ ⟨a, hau₁⟩).1 ∈ branch T₂ r₂ (e u₁).1 := (φ u₁ ⟨a, hau₁⟩).2
          have hfb : (φ u₂ ⟨b, hbu₂⟩).1 ∈ branch T₂ r₂ (e u₂).1 := (φ u₂ ⟨b, hbu₂⟩).2
          have hfb_ne : (φ u₂ ⟨b, hbu₂⟩).1 ≠ r₂ := by
            intro h; rw [h] at hfb; exact notMem_branch_self T₂ r₂ (e u₂).1 hfb
          have hfb_in1 : (φ u₂ ⟨b, hbu₂⟩).1 ∈ branch T₂ r₂ (e u₁).1 := branch_closed hfa hadj hfb_ne
          exact hu (e.injective (huniq2 hfb_in1 hfb))
        · intro hadj
          exfalso
          have hb_in1 : b ∈ branch T₁ r₁ u₁.1 := branch_closed hau₁ hadj hb
          exact hu (huniq1 hb_in1 hbu₂)

lemma iso_of_toCTree_eq' {α β : Type} [Fintype α] [Fintype β]
    {T₁ : SimpleGraph α} {T₂ : SimpleGraph β} (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree)
    (r₁ : α) (r₂ : β) (heq : toCTree T₁ hT₁ r₁ = toCTree T₂ hT₂ r₂) :
    ∃ φ : T₁ ≃g T₂, φ r₁ = r₂ :=
  iso_of_toCTree_eq (Fintype.card α) rfl hT₁ hT₂ r₁ r₂ heq

lemma iso_of_bi_eq {α β : Type} [Fintype α] [Fintype β]
    {T₁ : SimpleGraph α} {T₂ : SimpleGraph β} (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree)
    {c₁ c₂ : α} {d₁ d₂ : β} (hc : T₁.Adj c₁ c₂) (hd : T₂.Adj d₁ d₂)
    (h1 : toCTree (T₁.induce (branch T₁ c₂ c₁ : Set α)) (branch_isTree hT₁ hc.symm)
            ⟨c₁, mem_branch_self hc.symm⟩ =
          toCTree (T₂.induce (branch T₂ d₂ d₁ : Set β)) (branch_isTree hT₂ hd.symm)
            ⟨d₁, mem_branch_self hd.symm⟩)
    (h2 : toCTree (T₁.induce (branch T₁ c₁ c₂ : Set α)) (branch_isTree hT₁ hc)
            ⟨c₂, mem_branch_self hc⟩ =
          toCTree (T₂.induce (branch T₂ d₁ d₂ : Set β)) (branch_isTree hT₂ hd)
            ⟨d₂, mem_branch_self hd⟩) :
    Nonempty (T₁ ≃g T₂) := by
  obtain ⟨φ₁, hφ₁⟩ := iso_of_toCTree_eq' (branch_isTree hT₁ hc.symm) (branch_isTree hT₂ hd.symm) _ _ h1
  obtain ⟨φ₂, hφ₂⟩ := iso_of_toCTree_eq' (branch_isTree hT₁ hc) (branch_isTree hT₂ hd) _ _ h2
  obtain ⟨hd1, hu1⟩ := branch_edge_compl hT₁ hc
  obtain ⟨hd2, hu2⟩ := branch_edge_compl hT₂ hd
  have hside1 : ∀ x : α, x ∉ branch T₁ c₂ c₁ → x ∈ branch T₁ c₁ c₂ := fun x hx =>
    (Finset.mem_union.mp (hu1 ▸ Finset.mem_univ x)).resolve_right hx
  have hside2 : ∀ y : β, y ∉ branch T₂ d₂ d₁ → y ∈ branch T₂ d₁ d₂ := fun y hy =>
    (Finset.mem_union.mp (hu2 ▸ Finset.mem_univ y)).resolve_right hy
  let toF : α → β := fun x =>
    if hx : x ∈ branch T₁ c₂ c₁ then (φ₁ ⟨x, hx⟩).1 else (φ₂ ⟨x, hside1 x hx⟩).1
  let invF : β → α := fun y =>
    if hy : y ∈ branch T₂ d₂ d₁ then (φ₁.symm ⟨y, hy⟩).1 else (φ₂.symm ⟨y, hside2 y hy⟩).1
  have hleft : Function.LeftInverse invF toF := by
    intro x
    by_cases hx : x ∈ branch T₁ c₂ c₁
    · simp only [toF, invF, dif_pos hx]
      rw [dif_pos (Finset.mem_coe.mp (φ₁ ⟨x, hx⟩).2)]; simp
    · have hnot : (φ₂ ⟨x, hside1 x hx⟩).1 ∉ branch T₂ d₂ d₁ := fun hm =>
        Finset.disjoint_left.mp hd2 (φ₂ ⟨x, hside1 x hx⟩).2 hm
      simp only [toF, invF, dif_neg hx, dif_neg hnot]; simp
  have hright : Function.RightInverse invF toF := by
    intro y
    by_cases hy : y ∈ branch T₂ d₂ d₁
    · simp only [toF, invF, dif_pos hy]
      rw [dif_pos (Finset.mem_coe.mp (φ₁.symm ⟨y, hy⟩).2)]; simp
    · have hnot : (φ₂.symm ⟨y, hside2 y hy⟩).1 ∉ branch T₁ c₂ c₁ := fun hm =>
        Finset.disjoint_left.mp hd1 (φ₂.symm ⟨y, hside2 y hy⟩).2 hm
      simp only [toF, invF, dif_neg hy, dif_neg hnot]; simp
  have hcross : ∀ {W : Type} [Fintype W] {T : SimpleGraph W} (hT : T.IsTree) {u v a b : W},
      T.Adj u v → a ∈ branch T v u → b ∈ branch T u v → (T.Adj a b ↔ a = u ∧ b = v) := by
    intro W _ T hT u v a b huv ha hb
    constructor
    · intro hab
      have hdisj := (branch_edge_compl hT huv.symm).1
      have hbv : b = v := by
        by_contra hne
        exact Finset.disjoint_left.mp hdisj (branch_closed ha hab hne) hb
      subst hbv
      have hau : a = u := by
        by_contra hne
        exact Finset.disjoint_left.mp (branch_disjoint hT hab.symm huv.symm hne)
          (mem_branch_self hab.symm) ha
      exact ⟨hau, rfl⟩
    · rintro ⟨rfl, rfl⟩; exact huv
  refine ⟨⟨⟨toF, invF, hleft, hright⟩, ?_⟩⟩
  intro a b
  show T₂.Adj (toF a) (toF b) ↔ T₁.Adj a b
  by_cases ha : a ∈ branch T₁ c₂ c₁ <;> by_cases hb : b ∈ branch T₁ c₂ c₁
  · simp only [toF, dif_pos ha, dif_pos hb]
    exact φ₁.map_rel_iff (a := ⟨a, ha⟩) (b := ⟨b, hb⟩)
  · simp only [toF, dif_pos ha, dif_neg hb]
    rw [hcross hT₂ hd (φ₁ ⟨a, ha⟩).2 (φ₂ ⟨b, hside1 b hb⟩).2,
        hcross hT₁ hc ha (hside1 b hb)]
    have h1' : (φ₁ ⟨a, ha⟩).1 = d₁ ↔ a = c₁ := by
      constructor
      · intro h
        exact congrArg Subtype.val (φ₁.injective (Subtype.ext (h.trans (congrArg Subtype.val hφ₁).symm)))
      · intro h; subst h; exact congrArg Subtype.val hφ₁
    have h2' : (φ₂ ⟨b, hside1 b hb⟩).1 = d₂ ↔ b = c₂ := by
      constructor
      · intro h
        exact congrArg Subtype.val (φ₂.injective (Subtype.ext (h.trans (congrArg Subtype.val hφ₂).symm)))
      · intro h; subst h; exact congrArg Subtype.val hφ₂
    rw [h1', h2']
  · simp only [toF, dif_neg ha, dif_pos hb]
    rw [T₂.adj_comm, T₁.adj_comm]
    rw [hcross hT₂ hd (φ₁ ⟨b, hb⟩).2 (φ₂ ⟨a, hside1 a ha⟩).2,
        hcross hT₁ hc hb (hside1 a ha)]
    have h1' : (φ₁ ⟨b, hb⟩).1 = d₁ ↔ b = c₁ := by
      constructor
      · intro h
        exact congrArg Subtype.val (φ₁.injective (Subtype.ext (h.trans (congrArg Subtype.val hφ₁).symm)))
      · intro h; subst h; exact congrArg Subtype.val hφ₁
    have h2' : (φ₂ ⟨a, hside1 a ha⟩).1 = d₂ ↔ a = c₂ := by
      constructor
      · intro h
        exact congrArg Subtype.val (φ₂.injective (Subtype.ext (h.trans (congrArg Subtype.val hφ₂).symm)))
      · intro h; subst h; exact congrArg Subtype.val hφ₂
    rw [h1', h2']
  · simp only [toF, dif_neg ha, dif_neg hb]
    exact φ₂.map_rel_iff (a := ⟨a, hside1 a ha⟩) (b := ⟨b, hside1 b hb⟩)

lemma degree_eq_ncard {W : Type} [Fintype W] (T : SimpleGraph W) (v : W)
    {inst : Fintype (T.neighborSet v)} :
    @SimpleGraph.degree W T v inst = (T.neighborSet v).ncard := by
  have h1 : @SimpleGraph.degree W T v inst = (T.neighborFinset v).card := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]
  rw [h1, ← Set.ncard_coe_finset, SimpleGraph.coe_neighborFinset]

/-- Degree in a branch `branch T r u` compared to degree in `T` (in instance-free `Set.ncard` form). -/
lemma ncard_neighborSet_branch {W : Type} [Fintype W] {T : SimpleGraph W} (hT : T.IsTree)
    {r u : W} (hru : T.Adj r u) (x : (branch T r u : Set W)) :
    ((T.induce (branch T r u : Set W)).neighborSet x).ncard + (if x.1 = u then 1 else 0) =
      (T.neighborSet x.1).ncard := by
  rw [← degree_eq_ncard, ← degree_eq_ncard,
      ← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  have himg : ((T.induce (branch T r u : Set W)).neighborFinset x).image Subtype.val =
      (T.neighborFinset x.1).erase r := by
    ext y
    simp only [Finset.mem_image, SimpleGraph.mem_neighborFinset, Finset.mem_erase]
    constructor
    · rintro ⟨z, hxz, rfl⟩
      refine ⟨?_, hxz⟩
      intro h
      have hz : z.1 ∈ branch T r u := Finset.mem_coe.mp z.2
      rw [h] at hz
      exact notMem_branch_self T r u hz
    · rintro ⟨hyr, hxy⟩
      exact ⟨⟨y, branch_closed x.2 hxy hyr⟩, hxy, rfl⟩
  have hcard : ((T.induce (branch T r u : Set W)).neighborFinset x).card =
      ((T.neighborFinset x.1).erase r).card := by
    rw [← himg, Finset.card_image_of_injective _ Subtype.val_injective]
  rw [hcard]
  by_cases hxu : x.1 = u
  · rw [if_pos hxu]
    have hrmem : r ∈ T.neighborFinset x.1 :=
      (SimpleGraph.mem_neighborFinset T x.1 r).mpr (by rw [hxu]; exact hru.symm)
    exact Finset.card_erase_add_one hrmem
  · rw [if_neg hxu, add_zero]
    have hrnot : r ∉ T.neighborFinset x.1 := by
      intro hrm
      have hxr : T.Adj r x.1 := ((SimpleGraph.mem_neighborFinset T x.1 r).mp hrm).symm
      exact Finset.disjoint_left.mp (branch_disjoint hT hxr hru hxu) (mem_branch_self hxr) x.2
    rw [Finset.erase_eq_of_notMem hrnot]

lemma toCTree_isPath_iff : ∀ (n : ℕ) {W : Type} [Fintype W], Fintype.card W = n →
    ∀ (T : SimpleGraph W) (hT : T.IsTree) (r : W),
      (toCTree T hT r).IsPath ↔ (T.neighborSet r).ncard ≤ 1 ∧ ∀ x : W, (T.neighborSet x).ncard ≤ 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro W _ hW T hT r
    have hdeg : (toCTree T hT r).rootDeg = (T.neighborSet r).ncard := by
      rw [toCTree_rootDeg, degree_eq_ncard]
    by_cases h0 : (T.neighborSet r).ncard = 0
    · have hch0 : children (toCTree T hT r) = 0 :=
        Multiset.card_eq_zero.mp (by rw [← CTree.rootDeg, hdeg, h0])
      have hleaf : toCTree T hT r = CTree.leaf := by
        rw [← mkNode_children (toCTree_isCanon' T hT r), hch0, mkNode_zero]
      have hsz1 : Fintype.card W = 1 := by
        rw [← toCTree_size' T hT r, hleaf]; simp [CTree.leaf, CTree.size]
      rw [hleaf]
      refine ⟨fun _ => ⟨by omega, fun x => ?_⟩, fun _ => isPath_leaf⟩
      have hxr : x = r := by
        by_contra hne
        have h2 : 2 ≤ Fintype.card W := by
          have : ({x, r} : Finset W).card = 2 := Finset.card_pair hne
          have hle := Finset.card_le_card (Finset.subset_univ ({x, r} : Finset W))
          rw [Finset.card_univ] at hle; omega
        omega
      rw [hxr, h0]; omega
    · by_cases h1 : (T.neighborSet r).ncard = 1
      · have hcard1 : (T.neighborFinset r).card = 1 := by
          rw [SimpleGraph.card_neighborFinset_eq_degree, degree_eq_ncard]; exact h1
        obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hcard1
        have hru : T.Adj r u := (SimpleGraph.mem_neighborFinset T r u).mp (hu ▸ Finset.mem_singleton_self u)
        have hch1 : children (toCTree T hT r) =
            {toCTree (T.induce (branch T r u : Set W)) (branch_isTree hT hru) ⟨u, mem_branch_self hru⟩} := by
          rw [children_toCTree]
          have humem : u ∈ T.neighborFinset r := hu ▸ Finset.mem_singleton_self u
          have hattach : (T.neighborFinset r).attach = {⟨u, humem⟩} := by
            ext x
            simp only [Finset.mem_attach, Finset.mem_singleton, true_iff]
            apply Subtype.ext
            have hx : x.1 ∈ ({u} : Finset W) := hu ▸ x.2
            exact Finset.mem_singleton.mp hx
          have hval : (T.neighborFinset r).attach.val = {⟨u, humem⟩} := by
            rw [hattach]; rfl
          rw [hval, Multiset.map_singleton]
        have hplus : toCTree T hT r =
            CTree.plus (toCTree (T.induce (branch T r u : Set W)) (branch_isTree hT hru) ⟨u, mem_branch_self hru⟩) := by
          rw [← mkNode_children (toCTree_isCanon' T hT r), hch1]; rfl
        rw [hplus, isPath_plus_iff]
        have hlt : Fintype.card (branch T r u : Set W) < n := hW ▸ card_branch_lt T r u
        rw [ih _ hlt rfl]
        constructor
        · rintro ⟨hdu, hall⟩
          refine ⟨by omega, fun x => ?_⟩
          by_cases hxr : x = r
          · rw [hxr, h1]; omega
          · obtain ⟨w, hw, hxw⟩ := mem_branch_of_ne hT hxr
            rw [hu, Finset.mem_singleton] at hw
            subst hw
            have hd := ncard_neighborSet_branch hT hru ⟨x, hxw⟩
            dsimp only at hd
            have h1' := hall ⟨x, hxw⟩
            by_cases hxu : x = w
            · subst hxu
              simp only [↓reduceIte] at hd
              omega
            · rw [if_neg hxu] at hd; omega
        · rintro ⟨_, hall⟩
          refine ⟨?_, fun x => ?_⟩
          · have hd := ncard_neighborSet_branch hT hru ⟨u, mem_branch_self hru⟩
            dsimp only at hd
            rw [if_pos rfl] at hd
            have := hall u; omega
          · have hd := ncard_neighborSet_branch hT hru x
            have := hall x.1
            by_cases hxu : x.1 = u
            · rw [if_pos hxu] at hd; omega
            · rw [if_neg hxu] at hd; omega
      · have hge2 : 2 ≤ (T.neighborSet r).ncard := by omega
        have hnot_path : ¬ (toCTree T hT r).IsPath := by
          intro hp
          have hch_le : (children (toCTree T hT r)).card ≤ 1 := by
            cases ht : toCTree T hT r with
            | node cs =>
              rw [ht] at hp
              cases cs with
              | nil => simp [children]
              | cons c rest =>
                cases rest with
                | nil => simp [children]
                | cons _ _ => exact False.elim hp
          change (toCTree T hT r).rootDeg ≤ 1 at hch_le
          omega
        exact ⟨fun hp => absurd hp hnot_path, fun h => by omega⟩

end ToCTreeBridge
end Kelly

/-! ### Section 5: Leaf Deletion Bridge, Centroid Signature, and Kelly's Theorem -/

namespace Kelly

section FinalBridge
open Classical

private lemma leaf_notMem_path_of_ne {W : Type} [Fintype W] {T : SimpleGraph W}
    {x a b : W} (hx : (T.neighborSet x).ncard = 1) (ha : a ≠ x) (hb : b ≠ x)
    {p : T.Walk a b} (hp : p.IsPath) : x ∉ p.support := by
  induction p with
  | nil =>
    rw [SimpleGraph.Walk.support_nil, List.mem_singleton]
    exact ha.symm
  | @cons u v w huv q ih =>
    rw [SimpleGraph.Walk.support_cons, List.mem_cons]
    rintro (rfl | hx_in)
    · exact ha rfl
    · by_cases hvx : v = x
      · subst hvx
        cases q with
        | nil => exact hb rfl
        | @cons _ z _ hvz r =>
          have hnd := hp.support_nodup
          rw [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
          have huz : u ≠ z := fun h => hnd.1 (by simp [h])
          have hsub : ({u, z} : Set W) ⊆ T.neighborSet v := by
            intro t ht
            rcases ht with rfl | rfl
            · exact huv.symm
            · exact hvz
          have h2 : 2 ≤ (T.neighborSet v).ncard := by
            have hc := Set.ncard_le_ncard hsub (Set.toFinite _)
            rw [Set.ncard_pair huz] at hc
            exact hc
          omega
      · exact ih hvx hb hp.of_cons hx_in

/-- Helper: induced graph isomorphism between two equal underlying subsets of `W` (or `Subtype` nesting). -/
private lemma toCTree_induce_congr {W : Type} [Fintype W] {T : SimpleGraph W}
    {S₁ S₂ : Set W} (hT₁ : (T.induce S₁).IsTree) (hT₂ : (T.induce S₂).IsTree)
    (hS : S₁ = S₂) (r₁ : S₁) (r₂ : S₂) (hr : r₁.1 = r₂.1) :
    toCTree (T.induce S₁) hT₁ r₁ = toCTree (T.induce S₂) hT₂ r₂ := by
  let φ : (T.induce S₁) ≃g (T.induce S₂) :=
    { toFun := fun a => ⟨a.1, hS ▸ a.2⟩
      invFun := fun b => ⟨b.1, hS.symm ▸ b.2⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext rfl
      map_rel_iff' := Iff.rfl }
  have hφr : φ r₁ = r₂ := Subtype.ext hr
  rw [← hφr]
  exact toCTree_of_iso' hT₁ hT₂ φ r₁

private lemma mem_branch_iff {W : Type} [Fintype W] {T : SimpleGraph W} {r u x : W} :
    x ∈ branch T r u ↔
      ∃ (hx : x ≠ r) (hu : u ≠ r), (T.induce {y : W | y ≠ r}).Reachable ⟨u, hu⟩ ⟨x, hx⟩ := by
  simp [branch]

private lemma map_attach_eq_of_eq {α β : Type} {s₁ s₂ : Finset α} (h : s₁ = s₂)
    (f : {x // x ∈ s₁} → β) (g : {x // x ∈ s₂} → β)
    (hfg : ∀ (x : α) (h₁ : x ∈ s₁) (h₂ : x ∈ s₂), f ⟨x, h₁⟩ = g ⟨x, h₂⟩) :
    s₁.attach.val.map f = s₂.attach.val.map g := by
  subst h
  exact Multiset.map_congr rfl fun x _ => hfg x.1 x.2 x.2

private lemma branch_sub_induce_val {W : Type} [Fintype W] {T : SimpleGraph W} (hT : T.IsTree)
    {r u w : W} (hru : T.Adj r u) (huw : T.Adj u w) (hwr : w ≠ r) :
    Subtype.val '' ((branch (T.induce (branch T r u : Set W))
        ⟨u, mem_branch_self hru⟩ ⟨w, branch_closed (mem_branch_self hru) huw hwr⟩ :
        Finset (branch T r u : Set W)) : Set (branch T r u : Set W)) =
      (branch T u w : Set W) := by
  have hsub := branch_subset_of_adj hT hru huw hwr
  have hw_in : w ∈ branch T r u := branch_closed (mem_branch_self hru) huw hwr
  ext y
  simp only [Set.mem_image, Finset.mem_coe]
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [mem_branch_iff] at hz ⊢
    rcases hz with ⟨hzu, hwu, ⟨q⟩⟩
    refine ⟨fun h => hzu (Subtype.ext h), fun h => hwu (Subtype.ext h), ?_⟩
    let emb : ((T.induce (branch T r u : Set W)).induce {a | a ≠ ⟨u, mem_branch_self hru⟩}) →g
        (T.induce {b : W | b ≠ u}) :=
      ⟨fun a => ⟨a.1.1, fun h => a.2 (Subtype.ext h)⟩, fun h => h⟩
    exact ⟨q.map emb⟩
  · intro hy_in_uw
    have hy' := mem_branch_iff.mp hy_in_uw
    rcases hy' with ⟨hyu, hwu, ⟨q⟩⟩
    have hy_in_ru : y ∈ branch T r u := Finset.mem_of_mem_erase (hsub hy_in_uw)
    refine ⟨⟨y, hy_in_ru⟩, ?_, rfl⟩
    rw [mem_branch_iff]
    refine ⟨fun h => hyu (congrArg Subtype.val h),
      fun h => hwu (congrArg Subtype.val h), ?_⟩
    have hlift : ∀ {a b : {t : W | t ≠ u}} (p : (T.induce {t : W | t ≠ u}).Walk a b),
        a.1 ∈ branch T u w →
        ∃ (ha : a.1 ∈ branch T r u) (hb : b.1 ∈ branch T r u),
          ((T.induce (branch T r u : Set W)).induce {t | t ≠ ⟨u, mem_branch_self hru⟩}).Reachable
            ⟨⟨a.1, ha⟩, fun h => a.2 (congrArg Subtype.val h)⟩
            ⟨⟨b.1, hb⟩, fun h => b.2 (congrArg Subtype.val h)⟩ := by
      intro a b p
      induction p with
      | @nil a =>
        intro ha
        have ha' : a.1 ∈ branch T r u := Finset.mem_of_mem_erase (hsub ha)
        exact ⟨ha', ha', SimpleGraph.Reachable.refl _⟩
      | @cons a m b ham p ih =>
        intro ha
        have hm : m.1 ∈ branch T u w := branch_closed ha ham m.2
        have ha' : a.1 ∈ branch T r u := Finset.mem_of_mem_erase (hsub ha)
        obtain ⟨hm', hb', hr⟩ := ih hm
        refine ⟨ha', hb', (SimpleGraph.Adj.reachable ?_).trans hr⟩
        exact ham
    obtain ⟨_, _, hr⟩ := hlift q (mem_branch_self huw)
    exact hr

/-- Deleting a leaf `x` outside `branch T r u` leaves `branch T r u` intact. -/
private lemma branch_delete_leaf_other {W : Type} [Fintype W] {T : SimpleGraph W} (hT : T.IsTree)
    {r u u₀ x : W} (hru : T.Adj r u) (hru₀ : T.Adj r u₀) (hne : u ≠ u₀)
    (hx_in : x ∈ branch T r u₀) :
    Subtype.val '' ((branch (T.induce {y : W | y ≠ x})
        ⟨r, fun h => notMem_branch_self T r u₀ (by rw [← h] at hx_in; exact hx_in)⟩
        ⟨u, fun h => Finset.disjoint_left.mp (branch_disjoint hT hru hru₀ hne)
          (mem_branch_self hru) (by rw [h]; exact hx_in)⟩ :
        Finset {y : W | y ≠ x}) : Set {y : W | y ≠ x}) =
      (branch T r u : Set W) := by
  have hxr : r ≠ x := fun h => notMem_branch_self T r u₀ (by rw [← h] at hx_in; exact hx_in)
  have hxu : u ≠ x := fun h => Finset.disjoint_left.mp (branch_disjoint hT hru hru₀ hne)
    (mem_branch_self hru) (by rw [h]; exact hx_in)
  have hdisj := branch_disjoint hT hru hru₀ hne
  ext y
  simp only [Set.mem_image, Finset.mem_coe, branch, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨z, ⟨hzr, hur, ⟨q⟩⟩, rfl⟩
    refine ⟨fun h => hzr (Subtype.ext h), fun h => hur (Subtype.ext h), ?_⟩
    let emb : ((T.induce {t : W | t ≠ x}).induce {a | a ≠ ⟨r, hxr⟩}) →g (T.induce {t : W | t ≠ r}) :=
      ⟨fun a => ⟨a.1.1, fun h => a.2 (Subtype.ext h)⟩, fun h => h⟩
    exact ⟨q.map emb⟩
  · rintro ⟨hyr, hur, ⟨q⟩⟩
    have hy_in : y ∈ branch T r u := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyr, hur, ⟨q⟩⟩
    have hyx : y ≠ x := fun h => Finset.disjoint_left.mp hdisj hy_in (by rw [h]; exact hx_in)
    refine ⟨⟨y, hyx⟩, ⟨fun h => hyr (congrArg Subtype.val h), fun h => hur (congrArg Subtype.val h), ?_⟩, rfl⟩
    have hlift : ∀ {a b : {t : W | t ≠ r}} (p : (T.induce {t : W | t ≠ r}).Walk a b),
        a.1 ∈ branch T r u →
        ∃ (ha : a.1 ≠ x) (hb : b.1 ≠ x),
          ((T.induce {t : W | t ≠ x}).induce {t | t ≠ ⟨r, hxr⟩}).Reachable
            ⟨⟨a.1, ha⟩, fun h => a.2 (congrArg Subtype.val h)⟩
            ⟨⟨b.1, hb⟩, fun h => b.2 (congrArg Subtype.val h)⟩ := by
      intro a b p
      induction p with
      | @nil a =>
        intro ha
        have hax : a.1 ≠ x := fun h => Finset.disjoint_left.mp hdisj ha (by rw [h]; exact hx_in)
        exact ⟨hax, hax, SimpleGraph.Reachable.refl _⟩
      | @cons a m b ham p ih =>
        intro ha
        have hm : m.1 ∈ branch T r u := branch_closed ha ham m.2
        have hax : a.1 ≠ x := fun h => Finset.disjoint_left.mp hdisj ha (by rw [h]; exact hx_in)
        obtain ⟨hmx, hbx, hr⟩ := ih hm
        refine ⟨hax, hbx, (SimpleGraph.Adj.reachable ?_).trans hr⟩
        exact ham
    obtain ⟨_, _, hr⟩ := hlift q (mem_branch_self hru)
    exact hr

/-- Deleting a leaf `x ∈ branch T r u₀ \ {u₀}` replaces `branch T r u₀` by `(branch T r u₀) \ {x}`. -/
private lemma branch_delete_leaf_same {W : Type} [Fintype W] {T : SimpleGraph W} (_hT : T.IsTree)
    {r u₀ x : W} (_hru₀ : T.Adj r u₀) (hx_in : x ∈ branch T r u₀) (hx_ne : x ≠ u₀)
    (hx_leaf : (T.neighborSet x).ncard = 1) :
    Subtype.val '' ((branch (T.induce {y : W | y ≠ x})
        ⟨r, fun h => notMem_branch_self T r u₀ (by rw [← h] at hx_in; exact hx_in)⟩
        ⟨u₀, hx_ne.symm⟩ : Finset {y : W | y ≠ x}) : Set {y : W | y ≠ x}) =
      ((branch T r u₀).erase x : Set W) := by
  have hxr : r ≠ x := fun h => notMem_branch_self T r u₀ (by rw [← h] at hx_in; exact hx_in)
  ext y
  simp only [Set.mem_image, Finset.mem_coe, Finset.mem_erase, branch, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨z, ⟨hzr, hur, ⟨q⟩⟩, rfl⟩
    refine ⟨z.2, fun h => hzr (Subtype.ext h), fun h => hur (Subtype.ext h), ?_⟩
    let emb : ((T.induce {t : W | t ≠ x}).induce {a | a ≠ ⟨r, hxr⟩}) →g (T.induce {t : W | t ≠ r}) :=
      ⟨fun a => ⟨a.1.1, fun h => a.2 (Subtype.ext h)⟩, fun h => h⟩
    exact ⟨q.map emb⟩
  · rintro ⟨hyx, hyr, hur, ⟨q⟩⟩
    refine ⟨⟨y, hyx⟩, ⟨fun h => hyr (congrArg Subtype.val h),
      fun h => hur (congrArg Subtype.val h), ?_⟩, rfl⟩
    let p := q.toPath
    have hx_not : x ∉ (walkOfInduce p.1).support :=
      leaf_notMem_path_of_ne hx_leaf hx_ne.symm hyx (walkOfInduce_isPath p.2)
    have hlift : ∀ {a b : {t : W | t ≠ r}} (w : (T.induce {t : W | t ≠ r}).Walk a b),
        x ∉ (walkOfInduce w).support →
        ∃ (ha : a.1 ≠ x) (hb : b.1 ≠ x),
          ((T.induce {t : W | t ≠ x}).induce {t | t ≠ ⟨r, hxr⟩}).Reachable
            ⟨⟨a.1, ha⟩, fun h => a.2 (congrArg Subtype.val h)⟩
            ⟨⟨b.1, hb⟩, fun h => b.2 (congrArg Subtype.val h)⟩ := by
      intro a b w
      induction w with
      | @nil a =>
        intro hxnot
        have hax : a.1 ≠ x := fun h => hxnot (by rw [walkOfInduce, SimpleGraph.Walk.support_nil, List.mem_singleton]; exact h.symm)
        exact ⟨hax, hax, SimpleGraph.Reachable.refl _⟩
      | @cons a m b ham w ih =>
        intro hxnot
        rw [walkOfInduce, SimpleGraph.Walk.support_cons, List.mem_cons, not_or] at hxnot
        obtain ⟨hmx, hbx, hr⟩ := ih hxnot.2
        refine ⟨Ne.symm hxnot.1, hbx, (SimpleGraph.Adj.reachable ?_).trans hr⟩
        exact ham
    obtain ⟨_, _, hr⟩ := hlift p.1 hx_not
    exact hr

private lemma toCTree_induce_nested_eq {W : Type} [Fintype W] {T : SimpleGraph W}
    {S : Set W} {S' : Set S} {S₂ : Set W}
    {inst₁ : Fintype S'} {inst₂ : Fintype S₂}
    (hT₁ : ((T.induce S).induce S').IsTree) (hT₂ : (T.induce S₂).IsTree)
    (heq : Subtype.val '' S' = S₂)
    (r₁ : S') (r₂ : S₂) (hr : r₁.1.1 = r₂.1) :
    @toCTree S' inst₁ ((T.induce S).induce S') hT₁ r₁ =
      @toCTree S₂ inst₂ (T.induce S₂) hT₂ r₂ := by
  let φ : ((T.induce S).induce S') ≃g (T.induce S₂) :=
    { toFun := fun a => ⟨a.1.1, heq ▸ ⟨a.1, a.2, rfl⟩⟩
      invFun := fun b =>
        have hb : b.1 ∈ Subtype.val '' S' := heq.symm ▸ b.2
        ⟨Classical.choose hb, (Classical.choose_spec hb).1⟩
      left_inv := fun a => by
        apply Subtype.ext; apply Subtype.ext
        have ha : a.1.1 ∈ Subtype.val '' S' := ⟨a.1, a.2, rfl⟩
        exact (Classical.choose_spec ha).2
      right_inv := fun b => by
        apply Subtype.ext
        have hb : b.1 ∈ Subtype.val '' S' := heq.symm ▸ b.2
        exact (Classical.choose_spec hb).2
      map_rel_iff' := Iff.rfl }
  have hφr : φ r₁ = r₂ := Subtype.ext hr
  rw [← hφr]
  exact @toCTree_of_iso' _ _ inst₁ inst₂ _ _ hT₁ hT₂ φ r₁

/-- Helper: `toCTree` of an induced subgraph on a nested subtype `(T.induce S).induce S'` equals `toCTree` on `Subtype.val '' S'`. -/
private lemma toCTree_induce_nested {W : Type} [Fintype W] {T : SimpleGraph W}
    {S : Set W} {S' : Set S} {inst₁ : Fintype S'}
    (hT₁ : ((T.induce S).induce S').IsTree) (hT₂ : (T.induce (Subtype.val '' S')).IsTree)
    (r₁ : S') (r₂ : Subtype.val '' S') (hr : r₁.1.1 = r₂.1) :
    @toCTree S' inst₁ ((T.induce S).induce S') hT₁ r₁ = toCTree (T.induce (Subtype.val '' S')) hT₂ r₂ := by
  let φ : ((T.induce S).induce S') ≃g (T.induce (Subtype.val '' S')) :=
    { toFun := fun a => ⟨a.1.1, ⟨a.1, a.2, rfl⟩⟩
      invFun := fun b =>
        let h := Classical.choose_spec b.2
        ⟨Classical.choose b.2, h.1⟩
      left_inv := fun a => by
        apply Subtype.ext; apply Subtype.ext
        have h := Classical.choose_spec (show a.1.1 ∈ Subtype.val '' S' from ⟨a.1, a.2, rfl⟩)
        exact h.2
      right_inv := fun b => by
        apply Subtype.ext
        exact (Classical.choose_spec b.2).2
      map_rel_iff' := Iff.rfl }
  have hφr : φ r₁ = r₂ := Subtype.ext hr
  rw [← hφr]
  exact @toCTree_of_iso' _ _ inst₁ _ _ _ hT₁ hT₂ φ r₁

/-- The crown jewel leaf-deletion bridge: `CTree.deleteLeaves (toCTree T hT r)` equals the multiset of `toCTree (T - x) r` over all non-root leaves `x`. -/
lemma deleteLeaves_toCTree : ∀ (n : ℕ) {W : Type} [Fintype W], Fintype.card W = n →
    ∀ (T : SimpleGraph W) (hT : T.IsTree) (r : W),
      (toCTree T hT r).deleteLeaves =
        (Finset.univ.filter fun x : W => x ≠ r ∧ (T.neighborSet x).ncard = 1).attach.val.map
          fun (x : Subtype _) =>
            have hxr : x.1 ≠ r := (Finset.mem_filter.mp x.2).2.1
            have hW2 : 2 ≤ Fintype.card W := by
              have hcard : ({x.1, r} : Finset W).card = 2 := Finset.card_pair hxr
              have hle := Finset.card_le_card (Finset.subset_univ ({x.1, r} : Finset W))
              rw [Finset.card_univ] at hle; omega
            have hdeg1 : T.degree x.1 = 1 := by
              rw [degree_eq_ncard]; exact (Finset.mem_filter.mp x.2).2.2
            toCTree (T.induce {y : W | y ≠ x.1}) (delete_leaf_isTree hT hW2 hdeg1) ⟨r, hxr.symm⟩ := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro W _ hW T hT r
    let nrl := Finset.univ.filter fun x : W => x ≠ r ∧ (T.neighborSet x).ncard = 1
    let cardOf : {x : W // x ∈ nrl} → CTree := fun x =>
      have hxr : x.1 ≠ r := (Finset.mem_filter.mp x.2).2.1
      have hW2 : 2 ≤ Fintype.card W := by
        have hcard : ({x.1, r} : Finset W).card = 2 := Finset.card_pair hxr
        have hle := Finset.card_le_card (Finset.subset_univ ({x.1, r} : Finset W))
        rw [Finset.card_univ] at hle; omega
      have hdeg1 : T.degree x.1 = 1 := by
        rw [degree_eq_ncard]; exact (Finset.mem_filter.mp x.2).2.2
      toCTree (T.induce {y : W | y ≠ x.1}) (delete_leaf_isTree hT hW2 hdeg1) ⟨r, hxr.symm⟩
    change (toCTree T hT r).deleteLeaves = nrl.attach.val.map cardOf
    -- Partition `nrl` by which `branch T r u` (`u ∈ T.neighborFinset r`) each `x` belongs to!
    have hpart : nrl.attach.val.map cardOf =
        (T.neighborFinset r).attach.val.bind fun u =>
          (nrl.attach.filter fun x => x.1 ∈ branch T r u.1).val.map cardOf := by
      rw [← Multiset.map_bind]
      congr 1
      -- Prove `nrl.attach.val = (T.neighborFinset r).attach.val.bind (fun u => (nrl.attach.filter ...).val)`!
      ext x
      have hmem_part : ∀ (s : Finset {x : W // x ∈ nrl}) (u : {u : W // u ∈ T.neighborFinset r}),
          ((s.filter fun z => z.1 ∈ branch T r u.1).val).count x =
            if x ∈ s ∧ x.1 ∈ branch T r u.1 then 1 else 0 := by
        intro s u
        rw [Multiset.count_eq_of_nodup (Finset.nodup _)]
        simp
      have hcnt_bind : ∀ (M : Multiset {u : W // u ∈ T.neighborFinset r})
          (F : {u : W // u ∈ T.neighborFinset r} → Multiset {x : W // x ∈ nrl}),
          (M.bind F).count x = (M.map fun u => (F u).count x).sum := by
        intro M F
        induction M using Multiset.induction with
        | empty => simp
        | cons a as iha => simp [Multiset.cons_bind, Multiset.count_add, iha]
      rw [hcnt_bind]
      have hxr : x.1 ≠ r := (Finset.mem_filter.mp x.2).2.1
      obtain ⟨u₀, hu₀, hxu₀⟩ := mem_branch_of_ne hT hxr
      have hu₀_att : (⟨u₀, hu₀⟩ : {u : W // u ∈ T.neighborFinset r}) ∈ (T.neighborFinset r).attach.val :=
        Finset.mem_attach _ _
      have hcons := (Multiset.cons_erase hu₀_att).symm
      have hlhs : nrl.attach.val.count x = 1 := by
        rw [Multiset.count_eq_of_nodup (Finset.nodup _), if_pos (show x ∈ nrl.attach.val from Finset.mem_attach _ _)]
      rw [hlhs, hcons, Multiset.map_cons, Multiset.sum_cons]
      have hhead : ((nrl.attach.filter fun z => z.1 ∈ branch T r u₀).val).count x = 1 := by
        rw [hmem_part nrl.attach ⟨u₀, hu₀⟩, if_pos ⟨Finset.mem_attach _ _, hxu₀⟩]
      have htail : (((T.neighborFinset r).attach.val.erase ⟨u₀, hu₀⟩).map fun u =>
          ((nrl.attach.filter fun z => z.1 ∈ branch T r u.1).val).count x).sum = 0 := by
        have hzero : ∀ u ∈ (T.neighborFinset r).attach.val.erase ⟨u₀, hu₀⟩,
            ((nrl.attach.filter fun z => z.1 ∈ branch T r u.1).val).count x = 0 := by
          intro u hu
          have hne : u ≠ ⟨u₀, hu₀⟩ := by
            have hnd : (T.neighborFinset r).attach.val.Nodup := Finset.nodup _
            have hmem_er := Multiset.nodup_cons.mp (hcons ▸ hnd)
            intro heq; exact hmem_er.1 (heq ▸ hu)
          have hne' : u.1 ≠ u₀ := fun h => hne (Subtype.ext h)
          rw [hmem_part, if_neg]
          rintro ⟨_, hxu⟩
          exact Finset.disjoint_left.mp
            (branch_disjoint hT ((SimpleGraph.mem_neighborFinset T r u.1).mp u.2)
              ((SimpleGraph.mem_neighborFinset T r u₀).mp hu₀) hne') hxu hxu₀
        have hall0 : (((T.neighborFinset r).attach.val.erase ⟨u₀, hu₀⟩).map fun u =>
            ((nrl.attach.filter fun z => z.1 ∈ branch T r u.1).val).count x) =
            Multiset.replicate (((T.neighborFinset r).attach.val.erase ⟨u₀, hu₀⟩).card) 0 := by
          rw [Multiset.eq_replicate]
          refine ⟨by simp, fun k hk => ?_⟩
          obtain ⟨u, hu, rfl⟩ := Multiset.mem_map.mp hk
          exact hzero u hu
        rw [hall0]; simp
      rw [hhead, htail]
    rw [hpart, deleteLeaves_eq_bind, children_toCTree, Multiset.bind_map]
    apply Multiset.bind_congr
    intro u _
    have hru : T.Adj r u.1 := (SimpleGraph.mem_neighborFinset T r u.1).mp u.2
    let B := branch T r u.1
    let TB := T.induce (B : Set W)
    have hTB : TB.IsTree := branch_isTree hT hru
    let uB : (B : Set W) := ⟨u.1, mem_branch_self hru⟩
    let c := toCTree TB hTB uB
    have hc_size : c.size = B.card := by rw [toCTree_size', card_coe_finset]
    -- Compute `children (toCTree T hT r).erase c`!
    have hch_er : (children (toCTree T hT r)).erase c =
        ((T.neighborFinset r).attach.val.erase u).map fun w =>
          toCTree (T.induce (branch T r w.1 : Set W))
            (branch_isTree hT ((SimpleGraph.mem_neighborFinset T r w.1).mp w.2))
            ⟨w.1, mem_branch_self ((SimpleGraph.mem_neighborFinset T r w.1).mp w.2)⟩ := by
      have hu_mem : u ∈ (T.neighborFinset r).attach.val := Finset.mem_attach _ _
      rw [children_toCTree]
      conv_lhs => rw [← Multiset.cons_erase hu_mem, Multiset.map_cons]
      exact Multiset.erase_cons_head _ _
    by_cases hB1 : B.card = 1
    · -- Case 1: `B = {u.1}`, so `c = CTree.leaf`, and the unique `x ∈ nrl ∩ B` is `u.1`!
      have hc_leaf : c = CTree.leaf := size_eq_one_iff.mp (hc_size.trans hB1)
      rw [if_pos hc_leaf]
      have hBeq : B = {u.1} := by
        obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hB1
        have : u.1 ∈ ({z} : Finset W) := hz ▸ mem_branch_self hru
        rw [Finset.mem_singleton] at this
        rw [hz, this]
      have hu_deg1 : (T.neighborSet u.1).ncard = 1 := by
        have hd := ncard_neighborSet_branch hT hru uB
        dsimp only [uB] at hd
        rw [if_pos rfl] at hd
        have h0 : (TB.neighborSet uB).ncard = 0 := by
          rw [Set.ncard_eq_zero (Set.toFinite _)]
          ext z
          simp only [Set.mem_empty_iff_false, iff_false]
          intro hadj
          have hz1 : z.1 ∈ ({u.1} : Finset W) := hBeq ▸ Finset.mem_coe.mp z.2
          rw [Finset.mem_singleton] at hz1
          have hadj' : T.Adj u.1 z.1 := hadj
          rw [hz1] at hadj'
          exact T.loopless.irrefl u.1 hadj'
        dsimp only [TB, B, uB] at h0
        omega
      have hu_nrl : u.1 ∈ nrl := Finset.mem_filter.mpr ⟨Finset.mem_univ _, T.ne_of_adj hru.symm, hu_deg1⟩
      have hfilt_eq : (nrl.attach.filter fun x => x.1 ∈ B) = {⟨u.1, hu_nrl⟩} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_attach, true_and, Finset.mem_singleton]
        constructor
        · intro hxB
          have : x.1 ∈ ({u.1} : Finset W) := hBeq ▸ hxB
          exact Subtype.ext (Finset.mem_singleton.mp this)
        · rintro rfl; exact mem_branch_self hru
      have hval_eq : (nrl.attach.filter fun x => x.1 ∈ B).val = {⟨u.1, hu_nrl⟩} := by
        rw [hfilt_eq]; rfl
      rw [hval_eq, Multiset.map_singleton]
      congr 1
      -- Show `mkNode ((children (toCTree T hT r)).erase c) = cardOf ⟨u.1, hu_nrl⟩`!
      rw [children_toCTree] at hch_er
      rw [hch_er]
      dsimp only [cardOf]
      conv_rhs => rw [← mkNode_children (toCTree_isCanon' _ _ _)]
      congr 1
      rw [children_toCTree]
      -- Biject `(T.neighborFinset r).attach.val.erase u` with `((T.induce {y | y ≠ u.1}).neighborFinset ⟨r, _⟩).attach.val`!
      have hur : r ≠ u.1 := T.ne_of_adj hru
      let Tu := T.induce {y : W | y ≠ u.1}
      let eN : {w : {w : W // w ∈ T.neighborFinset r} // w ≠ u} ≃
          {w : {y : W | y ≠ u.1} // w ∈ Tu.neighborFinset ⟨r, hur⟩} :=
        { toFun := fun w =>
            ⟨⟨w.1.1, fun h => w.2 (Subtype.ext h)⟩,
             (SimpleGraph.mem_neighborFinset Tu ⟨r, hur⟩ _).mpr ((SimpleGraph.mem_neighborFinset T r w.1.1).mp w.1.2)⟩
          invFun := fun w =>
            ⟨⟨w.1.1, (SimpleGraph.mem_neighborFinset T r w.1.1).mpr ((SimpleGraph.mem_neighborFinset Tu ⟨r, hur⟩ _).mp w.2)⟩,
             fun h => w.1.2 (congrArg Subtype.val h)⟩
          left_inv := fun w => Subtype.ext (Subtype.ext rfl)
          right_inv := fun w => Subtype.ext (Subtype.ext rfl) }
      have hL : (T.neighborFinset r).attach.val.erase u =
          (Finset.univ : Finset {w : {w : W // w ∈ T.neighborFinset r} // w ≠ u}).val.map Subtype.val := by
        have h1 : ((T.neighborFinset r).attach.erase u).val = (T.neighborFinset r).attach.val.erase u := rfl
        rw [← h1]
        have h2 : (Finset.univ : Finset {w : {w : W // w ∈ T.neighborFinset r} // w ≠ u}).map
            ⟨Subtype.val, Subtype.val_injective⟩ = (T.neighborFinset r).attach.erase u := by
          ext w; simp [Finset.mem_erase]
        rw [← h2, Finset.map_val]; simp
      have hR : (Tu.neighborFinset ⟨r, hur⟩).attach.val =
          (Finset.univ : Finset {w : {w : W // w ∈ T.neighborFinset r} // w ≠ u}).val.map eN := by
        have h2 : (Finset.univ : Finset {w : {w : W // w ∈ T.neighborFinset r} // w ≠ u}).map eN.toEmbedding =
            (Tu.neighborFinset ⟨r, hur⟩).attach := by
          ext w
          simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_attach, iff_true,
            Equiv.coe_toEmbedding]
          exact ⟨eN.symm w, eN.apply_symm_apply w⟩
        rw [← h2, Finset.map_val]; rfl
      rw [hL]
      refine Eq.trans ?_ (map_attach_eq_of_eq (s₁ := Tu.neighborFinset ⟨r, hur⟩)
        (by ext x; simp [Tu])
        (fun w => toCTree (Tu.induce (branch Tu ⟨r, hur⟩ w.1 : Set {y : W | y ≠ u.1}))
          (branch_isTree (delete_leaf_isTree hT (by
            have hcard : ({u.1, r} : Finset W).card = 2 := Finset.card_pair (T.ne_of_adj hru.symm)
            have hle := Finset.card_le_card (Finset.subset_univ ({u.1, r} : Finset W))
            rw [Finset.card_univ] at hle; omega)
            (by rw [degree_eq_ncard]; exact hu_deg1)) ((SimpleGraph.mem_neighborFinset Tu ⟨r, hur⟩ w.1).mp w.2))
          ⟨w.1, mem_branch_self ((SimpleGraph.mem_neighborFinset Tu ⟨r, hur⟩ w.1).mp w.2)⟩)
        _ fun _ _ _ => toCTree_of_iso' _ _ SimpleGraph.Iso.refl _)
      rw [hR, Multiset.map_map, Multiset.map_map]
      apply Multiset.map_congr rfl
      intro w _
      have hrw : T.Adj r w.1.1 := (SimpleGraph.mem_neighborFinset T r w.1.1).mp w.1.2
      have hwne : w.1.1 ≠ u.1 := fun h => w.2 (Subtype.ext h)
      have himg := branch_delete_leaf_other hT hrw hru hwne (mem_branch_self hru)
      symm
      exact toCTree_induce_nested_eq _ _ himg _ _ rfl
    · -- Case 2: `2 ≤ B.card`, so `c ≠ CTree.leaf`, and `x ∈ nrl ∩ B` bijects with `nrl(TB, uB)`!
      have hB2 : 2 ≤ B.card := by
        have hpos : 0 < B.card := Finset.card_pos.mpr ⟨u.1, mem_branch_self hru⟩
        omega
      have hc_ne : c ≠ CTree.leaf := fun h => by
        rw [h] at hc_size; simp [CTree.leaf, CTree.size] at hc_size; omega
      rw [if_neg hc_ne]
      have hlt : Fintype.card (B : Set W) < n := hW ▸ card_branch_lt T r u.1
      rw [ih _ hlt rfl TB hTB uB]
      -- Biject non-root leaves of `(TB, uB)` with `nrl.attach.filter (·.1 ∈ B)`!
      let nrlB := Finset.univ.filter fun z : (B : Set W) => z ≠ uB ∧ (TB.neighborSet z).ncard = 1
      have heq_nrlB : ∀ (z : (B : Set W)), z ∈ nrlB ↔ z.1 ∈ nrl := by
        intro z
        simp only [nrlB, nrl, Finset.mem_filter, Finset.mem_univ, true_and]
        have hd := ncard_neighborSet_branch hT hru z
        have hzr : z.1 ≠ r := fun h => by
          have hzB : z.1 ∈ B := Finset.mem_coe.mp z.2
          rw [h] at hzB; exact notMem_branch_self T r u.1 hzB
        constructor
        · rintro ⟨hzu, hz1⟩
          have hzu' : z.1 ≠ u.1 := fun h => hzu (Subtype.ext h)
          rw [if_neg hzu', add_zero] at hd
          exact ⟨hzr, hd ▸ hz1⟩
        · rintro ⟨_, hz1⟩
          by_cases hzu : z.1 = u.1
          · exfalso
            rw [if_pos hzu] at hd
            have h0 : (TB.neighborSet z).ncard = 0 := by dsimp only [TB, B]; omega
            -- `B.card ≥ 2` and `TB` is connected, so `uB` has at least one neighbor in `TB`!
            have hex : ∃ y : (B : Set W), y ≠ z := by
              have hc : 2 ≤ Fintype.card (B : Set W) := by rw [card_coe_finset]; exact hB2
              have hpos : 0 < (Finset.univ.erase z).card := by
                rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]; omega
              obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
              exact ⟨y, (Finset.mem_erase.mp hy).1⟩
            obtain ⟨y, hy⟩ := hex
            obtain ⟨p⟩ := hTB.connected.preconnected z y
            cases p with
            | nil => exact hy rfl
            | @cons _ m _ hzm _ =>
              have hpos : 0 < (TB.neighborSet z).ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨m, hzm⟩
              omega
          · rw [if_neg hzu, add_zero] at hd
            exact ⟨fun h => hzu (congrArg Subtype.val h), hd.symm ▸ hz1⟩
      let eL : {z : (B : Set W) // z ∈ nrlB} ≃ {x : {x : W // x ∈ nrl} // x.1 ∈ B} :=
        { toFun := fun z => ⟨⟨z.1.1, (heq_nrlB z.1).mp z.2⟩, Finset.mem_coe.mp z.1.2⟩
          invFun := fun x => ⟨⟨x.1.1, Finset.mem_coe.mpr x.2⟩, (heq_nrlB ⟨x.1.1, Finset.mem_coe.mpr x.2⟩).mpr x.1.2⟩
          left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
          right_inv := fun _ => Subtype.ext (Subtype.ext rfl) }
      have hR_val : (nrl.attach.filter fun x => x.1 ∈ B).val =
          nrlB.attach.val.map (fun z => (eL z).1) := by
        have h1 : nrlB.attach.map ⟨fun z => (eL z).1, fun z₁ z₂ h => eL.injective (Subtype.ext h)⟩ =
            nrl.attach.filter fun x => x.1 ∈ B := by
          ext x
          simp only [Finset.mem_map, Finset.mem_attach, true_and, Finset.mem_filter]
          constructor
          · rintro ⟨z, rfl⟩; exact (eL z).2
          · intro hx; exact ⟨eL.symm ⟨x, hx⟩, congrArg Subtype.val (eL.apply_symm_apply ⟨x, hx⟩)⟩
        rw [← h1, Finset.map_val]; rfl
      rw [hR_val, Multiset.map_map, Multiset.map_map]
      apply map_attach_eq_of_eq (by ext z; simp [nrlB])
      intro z0 _ hz2
      let z : {x : (B : Set W) // x ∈ nrlB} := ⟨z0, hz2⟩
      -- Show `mkNode (toCTree (TB - z) uB ::ₘ (children (toCTree T r)).erase c) = cardOf (eL z).1`!
      have hzu : z.1.1 ≠ u.1 := fun h => (Finset.mem_filter.mp z.2).2.1 (Subtype.ext h)
      have hz_leaf : (T.neighborSet z.1.1).ncard = 1 :=
        (Finset.mem_filter.mp ((heq_nrlB z.1).mp z.2)).2.2
      have hzr : r ≠ z.1.1 := (Finset.mem_filter.mp ((heq_nrlB z.1).mp z.2)).2.1.symm
      have hzu' : u.1 ≠ z.1.1 := hzu.symm
      let Tz := T.induce {y : W | y ≠ z.1.1}
      dsimp only [Function.comp_apply, cardOf, eL, Equiv.coe_fn_mk]
      have hch_er' := hch_er
      rw [children_toCTree] at hch_er'
      rw [hch_er']
      conv_rhs => rw [← mkNode_children (toCTree_isCanon' _ _ _)]
      congr 1
      rw [children_toCTree]
      have hW2_z : 2 ≤ Fintype.card W := by
        have hcard : ({z.1.1, r} : Finset W).card = 2 := Finset.card_pair hzr.symm
        have hle := Finset.card_le_card (Finset.subset_univ ({z.1.1, r} : Finset W))
        rw [Finset.card_univ] at hle; omega
      have hTz_tree : Tz.IsTree := delete_leaf_isTree hT hW2_z (by rw [degree_eq_ncard]; exact hz_leaf)
      refine Eq.trans ?_ (map_attach_eq_of_eq (s₁ := Tz.neighborFinset ⟨r, hzr⟩)
        (by ext x; simp [Tz])
        (fun w => toCTree (Tz.induce (branch Tz ⟨r, hzr⟩ w.1 : Set {y : W | y ≠ z.1.1}))
          (branch_isTree hTz_tree ((SimpleGraph.mem_neighborFinset Tz ⟨r, hzr⟩ w.1).mp w.2))
          ⟨w.1, mem_branch_self ((SimpleGraph.mem_neighborFinset Tz ⟨r, hzr⟩ w.1).mp w.2)⟩)
        _ fun _ _ _ => toCTree_of_iso' _ _ SimpleGraph.Iso.refl _)
      -- In `Tz`, `⟨u.1, hzu'⟩` is a neighbor of `⟨r, hzr⟩`, and the remaining neighbors biject with `erase u`!
      have hu_mem_Tz : (⟨u.1, hzu'⟩ : {y : W | y ≠ z.1.1}) ∈ Tz.neighborFinset ⟨r, hzr⟩ :=
        (SimpleGraph.mem_neighborFinset Tz ⟨r, hzr⟩ ⟨u.1, hzu'⟩).mpr hru
      let uTz : {w : {y : W | y ≠ z.1.1} // w ∈ Tz.neighborFinset ⟨r, hzr⟩} := ⟨⟨u.1, hzu'⟩, hu_mem_Tz⟩
      have huTz_att : uTz ∈ (Tz.neighborFinset ⟨r, hzr⟩).attach.val := Finset.mem_attach _ _
      conv_rhs => rw [← Multiset.cons_erase huTz_att, Multiset.map_cons]
      congr 1
      · -- Head: `toCTree (TB - z) uB = toCTree (branch Tz r u) u`!
        have himg1 : Subtype.val '' ({y : (B : Set W) | y ≠ z.1} : Set (B : Set W)) =
            ((B.erase z.1.1 : Finset W) : Set W) := by
          ext y
          simp only [Set.mem_image, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_erase]
          constructor
          · rintro ⟨a, haz, rfl⟩; exact ⟨fun h => haz (Subtype.ext h), Finset.mem_coe.mp a.2⟩
          · rintro ⟨hyz, hyB⟩; exact ⟨⟨y, hyB⟩, fun h => hyz (congrArg Subtype.val h), rfl⟩
        have himg2 := branch_delete_leaf_same hT hru (Finset.mem_coe.mp z.1.2) hzu hz_leaf
        have hT_mid : (T.induce ((B.erase z.1.1 : Finset W) : Set W)).IsTree := by
          rw [← himg1]
          let φ : (TB.induce {y : (B : Set W) | y ≠ z.1}) ≃g (T.induce (Subtype.val '' {y : (B : Set W) | y ≠ z.1})) :=
            { toFun := fun a => ⟨a.1.1, ⟨a.1, a.2, rfl⟩⟩
              invFun := fun b => ⟨Classical.choose b.2, (Classical.choose_spec b.2).1⟩
              left_inv := fun a => Subtype.ext (Subtype.ext
                (Classical.choose_spec (show a.1.1 ∈ Subtype.val '' ({y : (B : Set W) | y ≠ z.1} : Set (B : Set W)) from ⟨a.1, a.2, rfl⟩)).2)
              right_inv := fun b => Subtype.ext (Classical.choose_spec b.2).2
              map_rel_iff' := Iff.rfl }
          have h1 : (TB.induce {y : (B : Set W) | y ≠ z.1}).IsTree :=
            delete_leaf_isTree hTB (by rw [card_coe_finset]; exact hB2)
              (by rw [degree_eq_ncard]; exact (Finset.mem_filter.mp z.2).2.2)
          have : Nonempty (Subtype.val '' ({y : (B : Set W) | y ≠ z.1} : Set (B : Set W))) :=
            ⟨⟨u.1, ⟨uB, fun h => hzu (congrArg Subtype.val h.symm), rfl⟩⟩⟩
          exact ⟨⟨fun a b => by
            obtain ⟨q⟩ := h1.connected.preconnected (φ.symm a) (φ.symm b)
            have q' := q.map φ.toHom
            change (T.induce _).Walk (φ (φ.symm a)) (φ (φ.symm b)) at q'
            rw [φ.apply_symm_apply, φ.apply_symm_apply] at q'
            exact ⟨q'⟩⟩, isAcyclic_induce hT.isAcyclic _⟩
        have hR1 : toCTree (Tz.induce (branch Tz ⟨r, hzr⟩ ⟨u.1, hzu'⟩ : Set {y : W | y ≠ z.1.1}))
            (branch_isTree hTz_tree ((SimpleGraph.mem_neighborFinset Tz ⟨r, hzr⟩ ⟨u.1, hzu'⟩).mp hu_mem_Tz))
            ⟨⟨u.1, hzu'⟩, mem_branch_self ((SimpleGraph.mem_neighborFinset Tz ⟨r, hzr⟩ ⟨u.1, hzu'⟩).mp hu_mem_Tz)⟩ =
            toCTree (T.induce ((B.erase z.1.1 : Finset W) : Set W)) hT_mid
              ⟨u.1, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hzu', mem_branch_self hru⟩)⟩ :=
          toCTree_induce_nested_eq _ hT_mid himg2 _ _ rfl
        refine Eq.trans ?_ hR1.symm
        exact toCTree_induce_nested_eq _ hT_mid himg1 _ _ rfl
      · -- Tail: remaining branches `w ≠ u` are isomorphic to `branch T r w`!
        let eN : {w : {w : W // w ∈ T.neighborFinset r} // w ≠ u} ≃
            {w : {w : {y : W | y ≠ z.1.1} // w ∈ Tz.neighborFinset ⟨r, hzr⟩} // w ≠ uTz} :=
          { toFun := fun w =>
              have hwz : w.1.1 ≠ z.1.1 := fun h =>
                Finset.disjoint_left.mp
                  (branch_disjoint hT ((SimpleGraph.mem_neighborFinset T r w.1.1).mp w.1.2) hru
                    (fun h' => w.2 (Subtype.ext h')))
                  (mem_branch_self ((SimpleGraph.mem_neighborFinset T r w.1.1).mp w.1.2))
                  (by rw [h]; exact Finset.mem_coe.mp z.1.2)
              ⟨⟨⟨w.1.1, hwz⟩,
                (SimpleGraph.mem_neighborFinset Tz ⟨r, hzr⟩ _).mpr ((SimpleGraph.mem_neighborFinset T r w.1.1).mp w.1.2)⟩,
               fun h => w.2 (Subtype.ext (congrArg (fun a => a.1.1) h))⟩
            invFun := fun w =>
              ⟨⟨w.1.1.1, (SimpleGraph.mem_neighborFinset T r w.1.1.1).mpr
                ((SimpleGraph.mem_neighborFinset Tz ⟨r, hzr⟩ _).mp w.1.2)⟩,
               fun h => w.2 (Subtype.ext (Subtype.ext
                 (congrArg (fun x : {x : W // x ∈ T.neighborFinset r} => x.1) h)))⟩
            left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
            right_inv := fun _ => Subtype.ext (Subtype.ext (Subtype.ext rfl)) }
        have hL : (T.neighborFinset r).attach.val.erase u =
            (Finset.univ : Finset {w : {w : W // w ∈ T.neighborFinset r} // w ≠ u}).val.map Subtype.val := by
          have h1 : ((T.neighborFinset r).attach.erase u).val = (T.neighborFinset r).attach.val.erase u := rfl
          rw [← h1]
          have h2 : (Finset.univ : Finset {w : {w : W // w ∈ T.neighborFinset r} // w ≠ u}).map
              ⟨Subtype.val, Subtype.val_injective⟩ = (T.neighborFinset r).attach.erase u := by
            ext w; simp [Finset.mem_erase]
          rw [← h2, Finset.map_val]; simp
        have hR : (Tz.neighborFinset ⟨r, hzr⟩).attach.val.erase uTz =
            (Finset.univ : Finset {w : {w : W // w ∈ T.neighborFinset r} // w ≠ u}).val.map (fun w => (eN w).1) := by
          have h1 : ((Tz.neighborFinset ⟨r, hzr⟩).attach.erase uTz).val =
              (Tz.neighborFinset ⟨r, hzr⟩).attach.val.erase uTz := rfl
          rw [← h1]
          have h2 : (Finset.univ : Finset {w : {w : W // w ∈ T.neighborFinset r} // w ≠ u}).map
              ⟨fun w => (eN w).1, fun w₁ w₂ h => eN.injective (Subtype.ext h)⟩ =
              (Tz.neighborFinset ⟨r, hzr⟩).attach.erase uTz := by
            ext w
            simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_erase,
              Finset.mem_attach, and_true]
            constructor
            · rintro ⟨a, rfl⟩; exact (eN a).2
            · intro hne; exact ⟨eN.symm ⟨w, hne⟩, congrArg Subtype.val (eN.apply_symm_apply ⟨w, hne⟩)⟩
          rw [← h2, Finset.map_val]; rfl
        rw [hL, hR, Multiset.map_map, Multiset.map_map]
        apply Multiset.map_congr rfl
        intro w _
        have hrw : T.Adj r w.1.1 := (SimpleGraph.mem_neighborFinset T r w.1.1).mp w.1.2
        have hwne : w.1.1 ≠ u.1 := fun h => w.2 (Subtype.ext h)
        have himg := branch_delete_leaf_other hT hrw hru hwne (Finset.mem_coe.mp z.1.2)
        symm
        exact toCTree_induce_nested_eq _ _ himg _ _ rfl

lemma deleteLeaves_toCTree' {W : Type} [Fintype W] (T : SimpleGraph W) (hT : T.IsTree) (r : W) :
    (toCTree T hT r).deleteLeaves =
      (Finset.univ.filter fun x : W => x ≠ r ∧ (T.neighborSet x).ncard = 1).attach.val.map
        fun (x : Subtype _) =>
          have hxr : x.1 ≠ r := (Finset.mem_filter.mp x.2).2.1
          have hW2 : 2 ≤ Fintype.card W := by
            have hcard : ({x.1, r} : Finset W).card = 2 := Finset.card_pair hxr
            have hle := Finset.card_le_card (Finset.subset_univ ({x.1, r} : Finset W))
            rw [Finset.card_univ] at hle; omega
          have hdeg1 : T.degree x.1 = 1 := by
            rw [degree_eq_ncard]; exact (Finset.mem_filter.mp x.2).2.2
          toCTree (T.induce {y : W | y ≠ x.1}) (delete_leaf_isTree hT hW2 hdeg1) ⟨r, hxr.symm⟩ :=
  deleteLeaves_toCTree (Fintype.card W) rfl T hT r

/-- Canonical centroid signature of any finite tree `T` on `N ≥ 2` vertices. -/
noncomputable def cenSig {W : Type} [Fintype W] (T : SimpleGraph W) (hT : T.IsTree)
    (hW : 2 ≤ Fintype.card W) : CenSig :=
  if h : ∃ c : W, 2 * weight T c < Fintype.card W then
    CenSig.uni (toCTree T hT (Classical.choose h))
  else
    have hbi : ∃ c₁ c₂ : W, T.Adj c₁ c₂ ∧
        2 * (branch T c₂ c₁).card = Fintype.card W ∧
        2 * (branch T c₁ c₂).card = Fintype.card W := by
      rcases centroid_dichotomy hT hW with ⟨c, hc, _⟩ | ⟨c₁, c₂, hadj, h1, h2, _⟩
      · exact absurd ⟨c, hc⟩ h
      · exact ⟨c₁, c₂, hadj, h1, h2⟩
    let c₁ := Classical.choose hbi
    let hbi2 := Classical.choose_spec hbi
    let c₂ := Classical.choose hbi2
    have hadj : T.Adj c₁ c₂ := (Classical.choose_spec hbi2).1
    CenSig.bi (mpair
      (toCTree (T.induce (branch T c₂ c₁ : Set W)) (branch_isTree hT hadj.symm) ⟨c₁, mem_branch_self hadj.symm⟩)
      (toCTree (T.induce (branch T c₁ c₂ : Set W)) (branch_isTree hT hadj) ⟨c₂, mem_branch_self hadj⟩))

lemma cenSig_eq_uni {W : Type} [Fintype W] {T : SimpleGraph W} (hT : T.IsTree)
    (hW : 2 ≤ Fintype.card W) {c : W} (hc : 2 * weight T c < Fintype.card W) :
    cenSig T hT hW = CenSig.uni (toCTree T hT c) := by
  unfold cenSig
  rw [dif_pos ⟨c, hc⟩]
  congr 1
  rcases centroid_dichotomy hT hW with ⟨c₀, hc₀, huniq⟩ | ⟨c₁, c₂, _, h1, h2, hw1, hw2, huniq⟩
  · have hcc₀ : c = c₀ := by
      by_contra hne; have := huniq c hne; omega
    have hch : Classical.choose (⟨c, hc⟩ : ∃ x, 2 * weight T x < Fintype.card W) = c₀ := by
      by_contra hne
      have := huniq _ hne
      have hspec := Classical.choose_spec (⟨c, hc⟩ : ∃ x, 2 * weight T x < Fintype.card W)
      omega
    rw [hch, hcc₀]
  · exfalso
    by_cases h1' : c = c₁
    · subst h1'; omega
    · by_cases h2' : c = c₂
      · subst h2'; omega
      · have := huniq c h1' h2'; omega

lemma cenSig_eq_bi {W : Type} [Fintype W] {T : SimpleGraph W} (hT : T.IsTree)
    (hW : 2 ≤ Fintype.card W) {c₁ c₂ : W} (hadj : T.Adj c₁ c₂)
    (h1 : 2 * (branch T c₂ c₁).card = Fintype.card W)
    (h2 : 2 * (branch T c₁ c₂).card = Fintype.card W) :
    cenSig T hT hW = CenSig.bi (mpair
      (toCTree (T.induce (branch T c₂ c₁ : Set W)) (branch_isTree hT hadj.symm) ⟨c₁, mem_branch_self hadj.symm⟩)
      (toCTree (T.induce (branch T c₁ c₂ : Set W)) (branch_isTree hT hadj) ⟨c₂, mem_branch_self hadj⟩)) := by
  have hno_uni : ¬ ∃ c : W, 2 * weight T c < Fintype.card W := by
    rintro ⟨c, hc⟩
    rcases centroid_dichotomy hT hW with ⟨c₀, _, huniq⟩ | ⟨d₁, d₂, _, hd1, hd2, hw1, hw2, huniq⟩
    · have hle1 := branch_card_le_weight hadj
      have hle2 := branch_card_le_weight hadj.symm
      by_cases hne : c₁ = c₀
      · subst hne; omega
      · by_cases hne2 : c₂ = c₀
        · subst hne2; omega
        · -- `c₀` lies in `branch T c₁ c₂` or `branch T c₂ c₁`; either way contradicts `2 * weight T c₀ < N`!
          have hw1 : weight T c₁ = (branch T c₁ c₂).card := by
            apply le_antisymm
            · unfold weight; apply Finset.sup_le; intro w hw
              have hcw := (SimpleGraph.mem_neighborFinset T c₁ w).mp hw
              by_cases hwc : w = c₂
              · subst hwc; exact le_rfl
              · have hsub := branch_subset_of_adj hT hadj.symm hcw hwc
                have := Finset.card_le_card hsub
                rw [Finset.card_erase_of_mem (mem_branch_self hadj.symm)] at this; omega
            · exact branch_card_le_weight hadj
          have := huniq c₁ hne; omega
    · by_cases h1' : c = d₁
      · subst h1'; omega
      · by_cases h2' : c = d₂
        · subst h2'; omega
        · have := huniq c h1' h2'; omega
  unfold cenSig
  rw [dif_neg hno_uni]
  rcases centroid_dichotomy hT hW with ⟨c₀, hc₀, _⟩ | ⟨d₁, d₂, hdadj, hd1, hd2, hdw1, hdw2, huniq⟩
  · exact absurd ⟨c₀, hc₀⟩ hno_uni
  · -- Any pair `(a, b)` satisfying `T.Adj a b`, `2 * |branch b a| = N`, `2 * |branch a b| = N` must be `{d₁, d₂}`!
    have hpair_eq : ∀ {a b : W}, T.Adj a b →
        2 * (branch T b a).card = Fintype.card W → 2 * (branch T a b).card = Fintype.card W →
        (a = d₁ ∧ b = d₂) ∨ (a = d₂ ∧ b = d₁) := by
      intro a b hab ha hb
      have hwa : weight T a = (branch T a b).card := by
        apply le_antisymm
        · unfold weight; apply Finset.sup_le; intro w hw
          have haw := (SimpleGraph.mem_neighborFinset T a w).mp hw
          by_cases hwb : w = b
          · subst hwb; exact le_rfl
          · have hsub := branch_subset_of_adj hT hab.symm haw hwb
            have := Finset.card_le_card hsub
            rw [Finset.card_erase_of_mem (mem_branch_self hab.symm)] at this; omega
        · exact branch_card_le_weight hab
      have hwb : weight T b = (branch T b a).card := by
        apply le_antisymm
        · unfold weight; apply Finset.sup_le; intro w hw
          have hbw := (SimpleGraph.mem_neighborFinset T b w).mp hw
          by_cases hwa' : w = a
          · subst hwa'; exact le_rfl
          · have hsub := branch_subset_of_adj hT hab hbw hwa'
            have := Finset.card_le_card hsub
            rw [Finset.card_erase_of_mem (mem_branch_self hab)] at this; omega
        · exact branch_card_le_weight hab.symm
      have ha_in : a = d₁ ∨ a = d₂ := by
        by_contra hnone; push Not at hnone
        have := huniq a hnone.1 hnone.2; omega
      have hb_in : b = d₁ ∨ b = d₂ := by
        by_contra hnone; push Not at hnone
        have := huniq b hnone.1 hnone.2; omega
      rcases ha_in with rfl | rfl <;> rcases hb_in with rfl | rfl
      · exact absurd rfl (T.ne_of_adj hab)
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact absurd rfl (T.ne_of_adj hab)
    have hbi_pf : ∃ c₁ c₂ : W, T.Adj c₁ c₂ ∧
        2 * (branch T c₂ c₁).card = Fintype.card W ∧
        2 * (branch T c₁ c₂).card = Fintype.card W := ⟨c₁, c₂, hadj, h1, h2⟩
    let a := Classical.choose hbi_pf
    let b := Classical.choose (Classical.choose_spec hbi_pf)
    have hspec := Classical.choose_spec (Classical.choose_spec hbi_pf)
    have hab := hpair_eq hspec.1 hspec.2.1 hspec.2.2
    have hcd := hpair_eq hadj h1 h2
    have hsame_mpair : ∀ {x y : W} (hxy : T.Adj x y),
        (x = d₁ ∧ y = d₂) ∨ (x = d₂ ∧ y = d₁) →
        mpair
          (toCTree (T.induce (branch T y x : Set W)) (branch_isTree hT hxy.symm) ⟨x, mem_branch_self hxy.symm⟩)
          (toCTree (T.induce (branch T x y : Set W)) (branch_isTree hT hxy) ⟨y, mem_branch_self hxy⟩) =
        mpair
          (toCTree (T.induce (branch T d₂ d₁ : Set W)) (branch_isTree hT hdadj.symm) ⟨d₁, mem_branch_self hdadj.symm⟩)
          (toCTree (T.induce (branch T d₁ d₂ : Set W)) (branch_isTree hT hdadj) ⟨d₂, mem_branch_self hdadj⟩) := by
      intro x y hxy hcase
      rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact mpair_comm _ _
    change CenSig.bi _ = CenSig.bi _
    congr 1
    exact (hsame_mpair hspec.1 hab).trans (hsame_mpair hadj hcd).symm

lemma cenSig_of_iso {α β : Type} [Fintype α] [Fintype β]
    {T₁ : SimpleGraph α} {T₂ : SimpleGraph β}
    (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree)
    (hα : 2 ≤ Fintype.card α) (hβ : 2 ≤ Fintype.card β)
    (φ : T₁ ≃g T₂) :
    cenSig T₁ hT₁ hα = cenSig T₂ hT₂ hβ := by
  have hcard : Fintype.card α = Fintype.card β := Fintype.card_congr φ.toEquiv
  have hbranch_card : ∀ r u : α, (branch T₁ r u).card = (branch T₂ (φ r) (φ u)).card := by
    intro r u
    rw [← branch_map_iso φ r u, Finset.card_image_of_injective _ φ.injective]
  have hweight : ∀ v : α, weight T₁ v = weight T₂ (φ v) := by
    intro v
    have hnb : (T₁.neighborFinset v).image φ = T₂.neighborFinset (φ v) := by
      ext y
      simp only [Finset.mem_image, SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨x, hx, rfl⟩; exact φ.map_rel_iff.mpr hx
      · intro hy; exact ⟨φ.symm y, by simpa using φ.symm.map_rel_iff.mpr hy, φ.apply_symm_apply y⟩
    unfold weight
    rw [← hnb, Finset.sup_image]
    exact Finset.sup_congr rfl (fun u _ => hbranch_card v u)
  rcases centroid_dichotomy hT₁ hα with ⟨c, hc, _⟩ | ⟨c₁, c₂, hadj, h1, h2, _⟩
  · rw [cenSig_eq_uni hT₁ hα hc, cenSig_eq_uni hT₂ hβ (by rw [← hweight c, ← hcard]; exact hc)]
    congr 1
    exact toCTree_of_iso' hT₁ hT₂ φ c
  · have hadj2 : T₂.Adj (φ c₁) (φ c₂) := φ.map_rel_iff.mpr hadj
    rw [cenSig_eq_bi hT₁ hα hadj h1 h2,
        cenSig_eq_bi hT₂ hβ hadj2 (by rw [← hbranch_card c₂ c₁, ← hcard]; exact h1)
          (by rw [← hbranch_card c₁ c₂, ← hcard]; exact h2)]
    congr 1
    have himg1 := branch_map_iso φ c₂ c₁
    have himg2 := branch_map_iso φ c₁ c₂
    let ψ₁ : (T₁.induce (branch T₁ c₂ c₁ : Set α)) ≃g (T₂.induce (branch T₂ (φ c₂) (φ c₁) : Set β)) :=
      { toFun := fun x => ⟨φ x.1, by rw [← himg1]; exact Finset.mem_image_of_mem φ x.2⟩
        invFun := fun y => ⟨φ.symm y.1, by
          have hy : y.1 ∈ (branch T₁ c₂ c₁).image φ := himg1.symm ▸ y.2
          obtain ⟨x, hx, hxy⟩ := Finset.mem_image.mp hy; rw [← hxy, φ.symm_apply_apply]; exact hx⟩
        left_inv := fun _ => Subtype.ext (φ.symm_apply_apply _)
        right_inv := fun _ => Subtype.ext (φ.apply_symm_apply _)
        map_rel_iff' := φ.map_rel_iff }
    let ψ₂ : (T₁.induce (branch T₁ c₁ c₂ : Set α)) ≃g (T₂.induce (branch T₂ (φ c₁) (φ c₂) : Set β)) :=
      { toFun := fun x => ⟨φ x.1, by rw [← himg2]; exact Finset.mem_image_of_mem φ x.2⟩
        invFun := fun y => ⟨φ.symm y.1, by
          have hy : y.1 ∈ (branch T₁ c₁ c₂).image φ := himg2.symm ▸ y.2
          obtain ⟨x, hx, hxy⟩ := Finset.mem_image.mp hy; rw [← hxy, φ.symm_apply_apply]; exact hx⟩
        left_inv := fun _ => Subtype.ext (φ.symm_apply_apply _)
        right_inv := fun _ => Subtype.ext (φ.apply_symm_apply _)
        map_rel_iff' := φ.map_rel_iff }
    have ht1 := toCTree_of_iso' (branch_isTree hT₁ hadj.symm) (branch_isTree hT₂ hadj2.symm) ψ₁ ⟨c₁, mem_branch_self hadj.symm⟩
    have ht2 := toCTree_of_iso' (branch_isTree hT₁ hadj) (branch_isTree hT₂ hadj2) ψ₂ ⟨c₂, mem_branch_self hadj⟩
    rw [ht1, ht2]
    rfl

/-- Leaf-deleted centroid-signature deck of a tree `T` on `N ≥ 3` vertices. -/
noncomputable def leafDeck {W : Type} [Fintype W] (T : SimpleGraph W) (hT : T.IsTree)
    (hW : 3 ≤ Fintype.card W) : Multiset CenSig :=
  (Finset.univ.filter fun v : W => (T.neighborSet v).ncard = 1).attach.val.map
    fun (v : Subtype _) =>
      have hv_deg : T.degree v.1 = 1 := by
        rw [degree_eq_ncard]; exact (Finset.mem_filter.mp v.2).2
      have hcard : 2 ≤ Fintype.card {y : W | y ≠ v.1} := by
        have hc : Fintype.card {y : W | y ≠ v.1} = Fintype.card W - 1 := by
          have h1 : Fintype.card {y : W | y ≠ v.1} = (Finset.univ.erase v.1).card := by
            rw [← card_coe_finset]
            exact Fintype.card_congr
              { toFun := fun a => ⟨a.1, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨a.2, Finset.mem_univ _⟩)⟩
                invFun := fun b => ⟨b.1, (Finset.mem_erase.mp (Finset.mem_coe.mp b.2)).1⟩
                left_inv := fun _ => Subtype.ext rfl
                right_inv := fun _ => Subtype.ext rfl }
          rw [h1, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
        omega
      cenSig (T.induce {y : W | y ≠ v.1}) (delete_leaf_isTree hT (by omega) hv_deg) hcard

lemma leafDeck_eq_of_sameDeck {V : Type} [Fintype V] (hV : 3 ≤ Fintype.card V)
    {G H : SimpleGraph V} (hG : G.IsTree) (hH : H.IsTree) (σ : V ≃ V)
    (hσ : ∀ v : V, Nonempty ((G.induce {u : V | u ≠ v}) ≃g (H.induce {u : V | u ≠ σ v})))
    (hdeg : ∀ v : V, G.degree v = H.degree (σ v)) :
    leafDeck G hG hV = leafDeck H hH hV := by
  have hnc : ∀ v : V, (G.neighborSet v).ncard = (H.neighborSet (σ v)).ncard := by
    intro v; rw [← degree_eq_ncard, ← degree_eq_ncard]; exact hdeg v
  let LG := Finset.univ.filter fun v : V => (G.neighborSet v).ncard = 1
  let LH := Finset.univ.filter fun v : V => (H.neighborSet v).ncard = 1
  let eL : {v : V // v ∈ LG} ≃ {w : V // w ∈ LH} :=
    { toFun := fun v => ⟨σ v.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hnc v.1).symm.trans (Finset.mem_filter.mp v.2).2⟩⟩
      invFun := fun w => ⟨σ.symm w.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have := hnc (σ.symm w.1); rw [σ.apply_symm_apply] at this; exact this.trans (Finset.mem_filter.mp w.2).2⟩⟩
      left_inv := fun _ => Subtype.ext (σ.symm_apply_apply _)
      right_inv := fun _ => Subtype.ext (σ.apply_symm_apply _) }
  unfold leafDeck
  have hR : LH.attach.val = LG.attach.val.map eL := by
    have hu : LG.attach.map eL.toEmbedding = LH.attach := by
      ext w
      simp only [Finset.mem_map, Finset.mem_attach, true_and, iff_true, Equiv.coe_toEmbedding]
      exact ⟨eL.symm w, eL.apply_symm_apply w⟩
    rw [← hu, Finset.map_val]; rfl
  change LG.attach.val.map _ = LH.attach.val.map _
  rw [hR, Multiset.map_map]
  apply Multiset.map_congr rfl
  intro v _
  dsimp only [Function.comp_apply]
  obtain ⟨φ⟩ := hσ v.1
  exact cenSig_of_iso _ _ _ _ φ

/-- Key lemma: for a bicentroidal tree `T` (`n = 2k ≥ 6`), `leafDeck T = biDeck A B`. -/
lemma leafDeck_eq_biDeck {W : Type} [Fintype W] {T : SimpleGraph W} (hT : T.IsTree)
    (hW : 5 ≤ Fintype.card W) {c₁ c₂ : W} (hadj : T.Adj c₁ c₂)
    (h1 : 2 * (branch T c₂ c₁).card = Fintype.card W)
    (h2 : 2 * (branch T c₁ c₂).card = Fintype.card W) :
    leafDeck T hT (by omega) =
      biDeck
        (toCTree (T.induce (branch T c₂ c₁ : Set W)) (branch_isTree hT hadj.symm) ⟨c₁, mem_branch_self hadj.symm⟩)
        (toCTree (T.induce (branch T c₁ c₂ : Set W)) (branch_isTree hT hadj) ⟨c₂, mem_branch_self hadj⟩) := by
  let B1 := branch T c₂ c₁
  let B2 := branch T c₁ c₂
  let T1 := T.induce (B1 : Set W)
  let T2 := T.induce (B2 : Set W)
  have hT1 : T1.IsTree := branch_isTree hT hadj.symm
  have hT2 : T2.IsTree := branch_isTree hT hadj
  let A := toCTree T1 hT1 ⟨c₁, mem_branch_self hadj.symm⟩
  let B := toCTree T2 hT2 ⟨c₂, mem_branch_self hadj⟩
  have hB1_ge3 : 3 ≤ B1.card := by dsimp only [B1]; omega
  have hB2_ge3 : 3 ≤ B2.card := by dsimp only [B2]; omega
  have hc1_not_leaf : (T.neighborSet c₁).ncard ≠ 1 := by
    have hd := ncard_neighborSet_branch hT hadj.symm ⟨c₁, mem_branch_self hadj.symm⟩
    dsimp only at hd; rw [if_pos rfl] at hd
    have hpos : 1 ≤ (T1.neighborSet ⟨c₁, mem_branch_self hadj.symm⟩).ncard := by
      have hne : ∃ y : (B1 : Set W), y ≠ ⟨c₁, mem_branch_self hadj.symm⟩ := by
        obtain ⟨y, hy⟩ := Finset.card_pos.mp
          (by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, card_coe_finset]; omega :
            0 < (Finset.univ.erase (⟨c₁, mem_branch_self hadj.symm⟩ : (B1 : Set W))).card)
        exact ⟨y, (Finset.mem_erase.mp hy).1⟩
      obtain ⟨y, hy⟩ := hne
      obtain ⟨p⟩ := hT1.connected.preconnected ⟨c₁, mem_branch_self hadj.symm⟩ y
      cases p with
      | nil => exact absurd rfl hy
      | @cons _ m _ hm _ => exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨m, hm⟩
    dsimp only [T1, B1] at hpos
    omega
  have hc2_not_leaf : (T.neighborSet c₂).ncard ≠ 1 := by
    have hd := ncard_neighborSet_branch hT hadj ⟨c₂, mem_branch_self hadj⟩
    dsimp only at hd; rw [if_pos rfl] at hd
    have hpos : 1 ≤ (T2.neighborSet ⟨c₂, mem_branch_self hadj⟩).ncard := by
      have hne : ∃ y : (B2 : Set W), y ≠ ⟨c₂, mem_branch_self hadj⟩ := by
        obtain ⟨y, hy⟩ := Finset.card_pos.mp
          (by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, card_coe_finset]; omega :
            0 < (Finset.univ.erase (⟨c₂, mem_branch_self hadj⟩ : (B2 : Set W))).card)
        exact ⟨y, (Finset.mem_erase.mp hy).1⟩
      obtain ⟨y, hy⟩ := hne
      obtain ⟨p⟩ := hT2.connected.preconnected ⟨c₂, mem_branch_self hadj⟩ y
      cases p with
      | nil => exact absurd rfl hy
      | @cons _ m _ hm _ => exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨m, hm⟩
    dsimp only [T2, B2] at hpos
    omega
  -- Helper: compute the contribution of leaves on ONE side `(u, v, huv)`!
  have hside_contrib : ∀ {u v : W} (huv : T.Adj u v)
      (hbu : 2 * (branch T v u).card = Fintype.card W)
      (hbv : 2 * (branch T u v).card = Fintype.card W)
      (hu_nleaf : (T.neighborSet u).ncard ≠ 1),
      let L := Finset.univ.filter fun x : W => (T.neighborSet x).ncard = 1
      (L.attach.filter fun x => x.1 ∈ branch T v u).val.map (fun (x : Subtype _) =>
        have hdeg : T.degree x.1 = 1 := by rw [degree_eq_ncard]; exact (Finset.mem_filter.mp x.2).2
        have hc2 : 2 ≤ Fintype.card {y : W | y ≠ x.1} := by
          have hc : Fintype.card {y : W | y ≠ x.1} = Fintype.card W - 1 := by
            have h1' : Fintype.card {y : W | y ≠ x.1} = (Finset.univ.erase x.1).card := by
              rw [← card_coe_finset]
              exact Fintype.card_congr
                { toFun := fun a => ⟨a.1, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨a.2, Finset.mem_univ _⟩)⟩
                  invFun := fun b => ⟨b.1, (Finset.mem_erase.mp (Finset.mem_coe.mp b.2)).1⟩
                  left_inv := fun _ => Subtype.ext rfl
                  right_inv := fun _ => Subtype.ext rfl }
            rw [h1', Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
          omega
        cenSig (T.induce {y : W | y ≠ x.1}) (delete_leaf_isTree hT (by omega) hdeg) hc2) =
      (toCTree (T.induce (branch T v u : Set W)) (branch_isTree hT huv.symm) ⟨u, mem_branch_self huv.symm⟩).deleteLeaves.map
        (fun A' => CenSig.uni (mkNode (A' ::ₘ children (toCTree (T.induce (branch T u v : Set W))
          (branch_isTree hT huv) ⟨v, mem_branch_self huv⟩)))) := by
    intro u v huv hbu hbv hu_nleaf L
    let Bu := branch T v u
    let Bv := branch T u v
    let Tu := T.induce (Bu : Set W)
    let Tv := T.induce (Bv : Set W)
    have hTu : Tu.IsTree := branch_isTree hT huv.symm
    have hTv : Tv.IsTree := branch_isTree hT huv
    rw [deleteLeaves_toCTree' Tu hTu ⟨u, mem_branch_self huv.symm⟩, Multiset.map_map]
    let nrlU := Finset.univ.filter fun z : (Bu : Set W) =>
      z ≠ ⟨u, mem_branch_self huv.symm⟩ ∧ (Tu.neighborSet z).ncard = 1
    have hmem_iff : ∀ z : (Bu : Set W), z ∈ nrlU ↔ z.1 ∈ L := by
      intro z
      simp only [nrlU, L, Finset.mem_filter, Finset.mem_univ, true_and]
      have hd := ncard_neighborSet_branch hT huv.symm z
      constructor
      · rintro ⟨hzu, hz1⟩
        have hzu' : z.1 ≠ u := fun h => hzu (Subtype.ext h)
        rw [if_neg hzu', add_zero] at hd
        exact hd ▸ hz1
      · intro hz1
        have hzu' : z.1 ≠ u := fun h => hu_nleaf (h ▸ hz1)
        rw [if_neg hzu', add_zero] at hd
        exact ⟨fun h => hzu' (congrArg Subtype.val h), hd.symm ▸ hz1⟩
    let eU : {z : (Bu : Set W) // z ∈ nrlU} ≃ {x : {x : W // x ∈ L} // x.1 ∈ Bu} :=
      { toFun := fun z => ⟨⟨z.1.1, (hmem_iff z.1).mp z.2⟩, Finset.mem_coe.mp z.1.2⟩
        invFun := fun x => ⟨⟨x.1.1, Finset.mem_coe.mpr x.2⟩, (hmem_iff ⟨x.1.1, Finset.mem_coe.mpr x.2⟩).mpr x.1.2⟩
        left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
        right_inv := fun _ => Subtype.ext (Subtype.ext rfl) }
    have hfilt_val : (L.attach.filter fun x => x.1 ∈ Bu).val = nrlU.attach.val.map (fun z => (eU z).1) := by
      have h1' : nrlU.attach.map ⟨fun z => (eU z).1, fun z₁ z₂ h => eU.injective (Subtype.ext h)⟩ =
          L.attach.filter fun x => x.1 ∈ Bu := by
        ext x
        simp only [Finset.mem_map, Finset.mem_attach, true_and, Finset.mem_filter]
        constructor
        · rintro ⟨z, rfl⟩; exact (eU z).2
        · intro hx; exact ⟨eU.symm ⟨x, hx⟩, congrArg Subtype.val (eU.apply_symm_apply ⟨x, hx⟩)⟩
      rw [← h1', Finset.map_val]; rfl
    rw [hfilt_val, Multiset.map_map]
    apply map_attach_eq_of_eq (by ext z; simp [nrlU])
    intro z0 hz1 _
    let z : {x : (Bu : Set W) // x ∈ nrlU} := ⟨z0, hz1⟩
    have hzu : z.1.1 ≠ u := fun h => (Finset.mem_filter.mp z.2).2.1 (Subtype.ext h)
    have hz_leaf : (T.neighborSet z.1.1).ncard = 1 := (Finset.mem_filter.mp ((hmem_iff z.1).mp z.2)).2
    have hzv : v ≠ z.1.1 := fun h =>
      notMem_branch_self T v u (by have hz2 := Finset.mem_coe.mp z.1.2; rw [← h] at hz2; exact hz2)
    have hzu' : u ≠ z.1.1 := hzu.symm
    let Tz := T.induce {y : W | y ≠ z.1.1}
    have hTz_card : Fintype.card {y : W | y ≠ z.1.1} = Fintype.card W - 1 := by
      have h1' : Fintype.card {y : W | y ≠ z.1.1} = (Finset.univ.erase z.1.1).card := by
        rw [← card_coe_finset]
        exact Fintype.card_congr
          { toFun := fun a => ⟨a.1, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨a.2, Finset.mem_univ _⟩)⟩
            invFun := fun b => ⟨b.1, (Finset.mem_erase.mp (Finset.mem_coe.mp b.2)).1⟩
            left_inv := fun _ => Subtype.ext rfl
            right_inv := fun _ => Subtype.ext rfl }
      rw [h1', Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    -- Show `⟨v, hzv⟩` is the unique centroid of `Tz` (`2 * weight Tz ⟨v, hzv⟩ < Fintype.card W - 1`)!
    have hv_cen : 2 * weight Tz ⟨v, hzv⟩ < Fintype.card {y : W | y ≠ z.1.1} := by
      rw [hTz_card]
      have hle : weight Tz ⟨v, hzv⟩ ≤ Bu.card - 1 := by
        unfold weight
        apply Finset.sup_le
        intro w hw
        have hvw : T.Adj v w.1 := (SimpleGraph.mem_neighborFinset Tz ⟨v, hzv⟩ w).mp hw
        by_cases hwu : w.1 = u
        · have himg := branch_delete_leaf_same hT huv.symm (Finset.mem_coe.mp z.1.2) hzu hz_leaf
          have hweq : w = ⟨u, hzu'⟩ := Subtype.ext hwu
          rw [hweq]
          have hc : (branch Tz ⟨v, hzv⟩ ⟨u, hzu'⟩).card = (Bu.erase z.1.1).card := by
            have := congrArg Set.ncard himg
            rw [Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset,
                Set.ncard_coe_finset] at this
            exact this
          rw [hc, Finset.card_erase_of_mem (Finset.mem_coe.mp z.1.2)]
        · have himg := branch_delete_leaf_other hT hvw huv.symm hwu (Finset.mem_coe.mp z.1.2)
          have hc : (branch Tz ⟨v, hzv⟩ w).card = (branch T v w.1).card := by
            have := congrArg Set.ncard himg
            rw [Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset,
                Set.ncard_coe_finset] at this
            exact this
          rw [hc]
          have hsub := branch_subset_of_adj hT huv hvw hwu
          have hle2 := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem (mem_branch_self huv)] at hle2
          dsimp only [Bu] at *
          omega
      dsimp only [Bu] at hle
      omega
    dsimp only [Function.comp_apply, eU, Equiv.coe_fn_mk]
    have hv_cen' : 2 * weight (T.induce {y : W | y ≠ z0.1}) ⟨v, hzv⟩ < Fintype.card {y : W | y ≠ z0.1} := hv_cen
    rw [cenSig_eq_uni _ _ hv_cen']
    congr 1
    conv_lhs => rw [← mkNode_children (toCTree_isCanon' _ _ _)]
    congr 1
    rw [children_toCTree, children_toCTree]
    have hTz_tree : Tz.IsTree := delete_leaf_isTree hT (by omega) (by rw [degree_eq_ncard]; exact hz_leaf)
    refine Eq.trans (map_attach_eq_of_eq (s₂ := Tz.neighborFinset ⟨v, hzv⟩)
      (by ext x; simp [Tz]) _
      (fun w => toCTree (Tz.induce (branch Tz ⟨v, hzv⟩ w.1 : Set {y : W | y ≠ z.1.1}))
        (branch_isTree hTz_tree ((SimpleGraph.mem_neighborFinset Tz ⟨v, hzv⟩ w.1).mp w.2))
        ⟨w.1, mem_branch_self ((SimpleGraph.mem_neighborFinset Tz ⟨v, hzv⟩ w.1).mp w.2)⟩)
      fun _ _ _ => toCTree_of_iso' _ _ SimpleGraph.Iso.refl _) ?_
    have hu_mem_Tz : (⟨u, hzu'⟩ : {y : W | y ≠ z.1.1}) ∈ Tz.neighborFinset ⟨v, hzv⟩ :=
      (SimpleGraph.mem_neighborFinset Tz ⟨v, hzv⟩ ⟨u, hzu'⟩).mpr huv.symm
    let uTz : {w : {y : W | y ≠ z.1.1} // w ∈ Tz.neighborFinset ⟨v, hzv⟩} := ⟨⟨u, hzu'⟩, hu_mem_Tz⟩
    have huTz_att : uTz ∈ (Tz.neighborFinset ⟨v, hzv⟩).attach.val := Finset.mem_attach _ _
    conv_lhs => rw [← Multiset.cons_erase huTz_att, Multiset.map_cons]
    congr 1
    · -- Head: `branch Tz v u ≃g Tu - z`!
      have himg1 : Subtype.val '' ({y : (Bu : Set W) | y ≠ z.1} : Set (Bu : Set W)) =
          ((Bu.erase z.1.1 : Finset W) : Set W) := by
        ext y; simp only [Set.mem_image, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_erase]
        constructor
        · rintro ⟨a, haz, rfl⟩; exact ⟨fun h => haz (Subtype.ext h), Finset.mem_coe.mp a.2⟩
        · rintro ⟨hyz, hyB⟩; exact ⟨⟨y, hyB⟩, fun h => hyz (congrArg Subtype.val h), rfl⟩
      have himg2 := branch_delete_leaf_same hT huv.symm (Finset.mem_coe.mp z.1.2) hzu hz_leaf
      have hT_mid : (T.induce ((Bu.erase z.1.1 : Finset W) : Set W)).IsTree := by
        rw [← himg1]
        let φ : (Tu.induce {y : (Bu : Set W) | y ≠ z.1}) ≃g (T.induce (Subtype.val '' {y : (Bu : Set W) | y ≠ z.1})) :=
          { toFun := fun a => ⟨a.1.1, ⟨a.1, a.2, rfl⟩⟩
            invFun := fun b => ⟨Classical.choose b.2, (Classical.choose_spec b.2).1⟩
            left_inv := fun a => Subtype.ext (Subtype.ext
              (Classical.choose_spec (show a.1.1 ∈ Subtype.val '' ({y : (Bu : Set W) | y ≠ z.1} : Set (Bu : Set W)) from ⟨a.1, a.2, rfl⟩)).2)
            right_inv := fun b => Subtype.ext (Classical.choose_spec b.2).2
            map_rel_iff' := Iff.rfl }
        have h1' : (Tu.induce {y : (Bu : Set W) | y ≠ z.1}).IsTree :=
          delete_leaf_isTree hTu (by rw [card_coe_finset]; dsimp only [Bu]; omega)
            (by rw [degree_eq_ncard]; exact (Finset.mem_filter.mp z.2).2.2)
        have : Nonempty (Subtype.val '' ({y : (Bu : Set W) | y ≠ z.1} : Set (Bu : Set W))) :=
          ⟨⟨u, ⟨⟨u, mem_branch_self huv.symm⟩, fun h => hzu (congrArg Subtype.val h.symm), rfl⟩⟩⟩
        exact ⟨⟨fun a b => by
          obtain ⟨q⟩ := h1'.connected.preconnected (φ.symm a) (φ.symm b)
          have q' := q.map φ.toHom
          change (T.induce _).Walk (φ (φ.symm a)) (φ (φ.symm b)) at q'
          rw [φ.apply_symm_apply, φ.apply_symm_apply] at q'
          exact ⟨q'⟩⟩, isAcyclic_induce hT.isAcyclic _⟩
      have hL1 : toCTree (Tz.induce (branch Tz ⟨v, hzv⟩ ⟨u, hzu'⟩ : Set {y : W | y ≠ z.1.1}))
          (branch_isTree hTz_tree ((SimpleGraph.mem_neighborFinset Tz ⟨v, hzv⟩ ⟨u, hzu'⟩).mp hu_mem_Tz))
          ⟨⟨u, hzu'⟩, mem_branch_self ((SimpleGraph.mem_neighborFinset Tz ⟨v, hzv⟩ ⟨u, hzu'⟩).mp hu_mem_Tz)⟩ =
          toCTree (T.induce ((Bu.erase z.1.1 : Finset W) : Set W)) hT_mid
            ⟨u, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hzu', mem_branch_self huv.symm⟩)⟩ :=
        toCTree_induce_nested_eq _ hT_mid himg2 _ _ rfl
      refine hL1.trans (Eq.symm ?_)
      exact toCTree_induce_nested_eq _ hT_mid himg1 _ _ rfl
    · -- Tail: remaining neighbors of `v` in `Tz` biject with neighbors of `v` in `Tv`!
      let eN : {w : {w : {y : W | y ≠ z.1.1} // w ∈ Tz.neighborFinset ⟨v, hzv⟩} // w ≠ uTz} ≃
          {w : (Bv : Set W) // w ∈ Tv.neighborFinset ⟨v, mem_branch_self huv⟩} :=
        { toFun := fun w =>
            have hvw : T.Adj v w.1.1.1 := (SimpleGraph.mem_neighborFinset Tz ⟨v, hzv⟩ w.1.1).mp w.1.2
            have hwu : w.1.1.1 ≠ u := fun h => w.2 (Subtype.ext (Subtype.ext h))
            have hwBv : w.1.1.1 ∈ Bv := branch_closed (mem_branch_self huv) hvw hwu
            ⟨⟨w.1.1.1, hwBv⟩, (SimpleGraph.mem_neighborFinset Tv ⟨v, mem_branch_self huv⟩ _).mpr hvw⟩
          invFun := fun w =>
            have hvw : T.Adj v w.1.1 := (SimpleGraph.mem_neighborFinset Tv ⟨v, mem_branch_self huv⟩ w.1).mp w.2
            have hwu : w.1.1 ≠ u := fun h =>
              notMem_branch_self T u v (by have hw2 := Finset.mem_coe.mp w.1.2; rw [h] at hw2; exact hw2)
            have hwz : w.1.1 ≠ z.1.1 := fun h =>
              Finset.disjoint_left.mp (branch_edge_compl hT huv).1
                (Finset.mem_coe.mp w.1.2) (by rw [h]; exact Finset.mem_coe.mp z.1.2)
            ⟨⟨⟨w.1.1, hwz⟩, (SimpleGraph.mem_neighborFinset Tz ⟨v, hzv⟩ _).mpr hvw⟩,
             fun h => hwu (congrArg (fun a => a.1.1) h)⟩
          left_inv := fun _ => Subtype.ext (Subtype.ext (Subtype.ext rfl))
          right_inv := fun _ => Subtype.ext (Subtype.ext rfl) }
      have hL : (Tz.neighborFinset ⟨v, hzv⟩).attach.val.erase uTz =
          (Finset.univ : Finset {w : {w : {y : W | y ≠ z.1.1} // w ∈ Tz.neighborFinset ⟨v, hzv⟩} // w ≠ uTz}).val.map Subtype.val := by
        have h1' : ((Tz.neighborFinset ⟨v, hzv⟩).attach.erase uTz).val =
            (Tz.neighborFinset ⟨v, hzv⟩).attach.val.erase uTz := rfl
        rw [← h1']
        have h2' : (Finset.univ : Finset {w : {w : {y : W | y ≠ z.1.1} // w ∈ Tz.neighborFinset ⟨v, hzv⟩} // w ≠ uTz}).map
            ⟨Subtype.val, Subtype.val_injective⟩ = (Tz.neighborFinset ⟨v, hzv⟩).attach.erase uTz := by
          ext w; simp [Finset.mem_erase]
        rw [← h2', Finset.map_val]; simp
      have hR : (Tv.neighborFinset ⟨v, mem_branch_self huv⟩).attach.val =
          (Finset.univ : Finset {w : {w : {y : W | y ≠ z.1.1} // w ∈ Tz.neighborFinset ⟨v, hzv⟩} // w ≠ uTz}).val.map eN := by
        have h2' : (Finset.univ : Finset {w : {w : {y : W | y ≠ z.1.1} // w ∈ Tz.neighborFinset ⟨v, hzv⟩} // w ≠ uTz}).map eN.toEmbedding =
            (Tv.neighborFinset ⟨v, mem_branch_self huv⟩).attach := by
          ext w
          simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_attach, iff_true, Equiv.coe_toEmbedding]
          exact ⟨eN.symm w, eN.apply_symm_apply w⟩
        rw [← h2', Finset.map_val]; rfl
      rw [hL]
      refine Eq.trans ?_ (map_attach_eq_of_eq (s₁ := Tv.neighborFinset ⟨v, mem_branch_self huv⟩)
        (by ext x; simp [Tv, Bv])
        (fun w => toCTree (Tv.induce (branch Tv ⟨v, mem_branch_self huv⟩ w.1 : Set (Bv : Set W)))
          (branch_isTree hTv ((SimpleGraph.mem_neighborFinset Tv ⟨v, mem_branch_self huv⟩ w.1).mp w.2))
          ⟨w.1, mem_branch_self ((SimpleGraph.mem_neighborFinset Tv ⟨v, mem_branch_self huv⟩ w.1).mp w.2)⟩)
        _ fun _ _ _ => toCTree_of_iso' _ _ SimpleGraph.Iso.refl _)
      rw [hR, Multiset.map_map, Multiset.map_map]
      apply Multiset.map_congr rfl
      intro w _
      have hvw : T.Adj v w.1.1.1 := (SimpleGraph.mem_neighborFinset Tz ⟨v, hzv⟩ w.1.1).mp w.1.2
      have hwu : w.1.1.1 ≠ u := fun h => w.2 (Subtype.ext (Subtype.ext h))
      have himg1 := branch_delete_leaf_other hT hvw huv.symm hwu (Finset.mem_coe.mp z.1.2)
      have himg2 := branch_sub_induce_val hT huv hvw hwu
      have hL1 : toCTree (Tz.induce (branch Tz ⟨v, hzv⟩ w.1.1 : Set {y : W | y ≠ z.1.1}))
          (branch_isTree hTz_tree ((SimpleGraph.mem_neighborFinset Tz ⟨v, hzv⟩ w.1.1).mp w.1.2))
          ⟨w.1.1, mem_branch_self ((SimpleGraph.mem_neighborFinset Tz ⟨v, hzv⟩ w.1.1).mp w.1.2)⟩ =
          toCTree (T.induce (branch T v w.1.1.1 : Set W)) (branch_isTree hT hvw) ⟨w.1.1.1, mem_branch_self hvw⟩ :=
        toCTree_induce_nested_eq _ (branch_isTree hT hvw) himg1 _ _ rfl
      refine hL1.trans (Eq.symm ?_)
      exact toCTree_induce_nested_eq _ (branch_isTree hT hvw) himg2 _ _ rfl
  -- Split `leafDeck T` across `B1` and `B2`!
  obtain ⟨hd, hu⟩ := branch_edge_compl hT hadj
  let L := Finset.univ.filter fun x : W => (T.neighborSet x).ncard = 1
  have hsplit : L.attach.val =
      (L.attach.filter fun x => x.1 ∈ B1).val + (L.attach.filter fun x => x.1 ∈ B2).val := by
    have hdisj : Disjoint (L.attach.filter fun x => x.1 ∈ B1) (L.attach.filter fun x => x.1 ∈ B2) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      exact Finset.disjoint_left.mp hd (Finset.mem_filter.mp hx2).2 (Finset.mem_filter.mp hx1).2
    have hunion : (L.attach.filter fun x => x.1 ∈ B1) ∪ (L.attach.filter fun x => x.1 ∈ B2) = L.attach := by
      ext x
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_attach, true_and, iff_true]
      have hx := hu ▸ Finset.mem_univ x.1
      exact (Finset.mem_union.mp hx).symm
    conv_lhs => rw [← hunion, ← Finset.disjUnion_eq_union _ _ hdisj]
    rfl
  unfold leafDeck biDeck
  change L.attach.val.map _ = _
  rw [hsplit, Multiset.map_add]
  rw [hside_contrib hadj h1 h2 hc1_not_leaf, hside_contrib hadj.symm h2 h1 hc2_not_leaf]

/-- Key lemma: for a unicentroidal tree `T` (`n ≥ 5`, unique centroid `c`), `leafDeck T = uniDeck n (toCTree T hT c)`. -/
lemma leafDeck_eq_uniDeck {W : Type} [Fintype W] {T : SimpleGraph W} (hT : T.IsTree)
    (hW : 5 ≤ Fintype.card W) {c : W} (hc : 2 * weight T c < Fintype.card W) :
    leafDeck T hT (by omega) = uniDeck (Fintype.card W) (toCTree T hT c) := by
  have hc_not_leaf : (T.neighborSet c).ncard ≠ 1 := by
    intro h1
    have hdeg1 : T.degree c = 1 := by rw [degree_eq_ncard]; exact h1
    rw [← SimpleGraph.card_neighborFinset_eq_degree] at hdeg1
    obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hdeg1
    have hsum := sum_branch_card hT c
    rw [hu, Finset.sum_singleton] at hsum
    have hcu : T.Adj c u := (SimpleGraph.mem_neighborFinset T c u).mp (hu ▸ Finset.mem_singleton_self u)
    have hle := branch_card_le_weight hcu
    omega
  unfold leafDeck uniDeck
  rw [deleteLeaves_toCTree' T hT c, Multiset.map_map]
  have hfilter_eq : (Finset.univ.filter fun v : W => (T.neighborSet v).ncard = 1) =
      (Finset.univ.filter fun x : W => x ≠ c ∧ (T.neighborSet x).ncard = 1) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => ⟨fun hxc => hc_not_leaf (hxc ▸ h), h⟩, fun h => h.2⟩
  -- Rewrite LHS filter using `hfilter_eq` via bijection on attach!
  let eF : {v : W // v ∈ Finset.univ.filter fun v : W => (T.neighborSet v).ncard = 1} ≃
      {x : W // x ∈ Finset.univ.filter fun x : W => x ≠ c ∧ (T.neighborSet x).ncard = 1} :=
    { toFun := fun v => ⟨v.1, hfilter_eq ▸ v.2⟩
      invFun := fun x => ⟨x.1, hfilter_eq.symm ▸ x.2⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext rfl }
  have hR_val : (Finset.univ.filter fun x : W => x ≠ c ∧ (T.neighborSet x).ncard = 1).attach.val =
      (Finset.univ.filter fun v : W => (T.neighborSet v).ncard = 1).attach.val.map eF := by
    have hu : (Finset.univ.filter fun v : W => (T.neighborSet v).ncard = 1).attach.map eF.toEmbedding =
        (Finset.univ.filter fun x : W => x ≠ c ∧ (T.neighborSet x).ncard = 1).attach := by
      ext x
      simp only [Finset.mem_map, Finset.mem_attach, true_and, iff_true, Equiv.coe_toEmbedding]
      exact ⟨eF.symm x, eF.apply_symm_apply x⟩
    rw [← hu, Finset.map_val]; rfl
  rw [hR_val, Multiset.map_map]
  apply Multiset.map_congr rfl
  intro v _
  have hv_leaf : (T.neighborSet v.1).ncard = 1 := (Finset.mem_filter.mp v.2).2
  have hvc : c ≠ v.1 := fun h => hc_not_leaf (h ▸ hv_leaf)
  let Tv := T.induce {y : W | y ≠ v.1}
  have hTv : Tv.IsTree := delete_leaf_isTree hT (by omega) (by rw [degree_eq_ncard]; exact hv_leaf)
  have hTv_card : Fintype.card {y : W | y ≠ v.1} = Fintype.card W - 1 := by
    have h1' : Fintype.card {y : W | y ≠ v.1} = (Finset.univ.erase v.1).card := by
      rw [← card_coe_finset]
      exact Fintype.card_congr
        { toFun := fun a => ⟨a.1, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨a.2, Finset.mem_univ _⟩)⟩
          invFun := fun b => ⟨b.1, (Finset.mem_erase.mp (Finset.mem_coe.mp b.2)).1⟩
          left_inv := fun _ => Subtype.ext rfl
          right_inv := fun _ => Subtype.ext rfl }
    rw [h1', Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  -- Every branch of `Tv` at `⟨c, hvc⟩` has size `≤ weight T c`, so `2 * size ≤ Fintype.card W - 1`!
  have hbr_le : ∀ u ∈ Tv.neighborFinset ⟨c, hvc⟩, 2 * (branch Tv ⟨c, hvc⟩ u).card ≤ Fintype.card W - 1 := by
    intro u hu
    have hcu : T.Adj c u.1 := (SimpleGraph.mem_neighborFinset Tv ⟨c, hvc⟩ u).mp hu
    have hsub : Subtype.val '' ((branch Tv ⟨c, hvc⟩ u : Finset {y : W | y ≠ v.1}) : Set {y : W | y ≠ v.1}) ⊆
        (branch T c u.1 : Set W) := by
      rintro y ⟨z, hz, rfl⟩
      simp only [Finset.mem_coe, branch, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      obtain ⟨hzr, hur, ⟨q⟩⟩ := hz
      let emb : (Tv.induce {a | a ≠ ⟨c, hvc⟩}) →g (T.induce {t : W | t ≠ c}) :=
        ⟨fun a => ⟨a.1.1, fun h => a.2 (Subtype.ext h)⟩, fun h => h⟩
      exact ⟨fun h => hzr (Subtype.ext h), fun h => hur (Subtype.ext h), ⟨q.map emb⟩⟩
    have hcard_le : (branch Tv ⟨c, hvc⟩ u).card ≤ (branch T c u.1).card := by
      have := Set.ncard_le_ncard hsub (Set.toFinite _)
      rw [Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset,
          Set.ncard_coe_finset] at this
      exact this
    have := branch_card_le_weight hcu
    omega
  let t' := toCTree Tv hTv ⟨c, hvc⟩
  change cenSig Tv hTv _ = uniCard (Fintype.card W) t'
  by_cases hbig : ∃ u ∈ Tv.neighborFinset ⟨c, hvc⟩, 2 * (branch Tv ⟨c, hvc⟩ u).card = Fintype.card W - 1
  · -- `Tv` is bicentroidal with central edge `{⟨c, hvc⟩, u}`!
    obtain ⟨u, hu, hu_eq⟩ := hbig
    have hcu : Tv.Adj ⟨c, hvc⟩ u := (SimpleGraph.mem_neighborFinset Tv ⟨c, hvc⟩ u).mp hu
    have hadd := card_branch_add_symm hTv hcu
    have h1' : 2 * (branch Tv ⟨c, hvc⟩ u).card = Fintype.card {y : W | y ≠ v.1} := by omega
    have h2' : 2 * (branch Tv u ⟨c, hvc⟩).card = Fintype.card {y : W | y ≠ v.1} := by omega
    rw [cenSig_eq_bi hTv _ hcu.symm h1' h2']
    let a := toCTree (Tv.induce (branch Tv ⟨c, hvc⟩ u : Set {y : W | y ≠ v.1})) (branch_isTree hTv hcu) ⟨u, mem_branch_self hcu⟩
    have ha_mem : a ∈ children t' := by
      rw [children_toCTree]
      exact Multiset.mem_map.mpr ⟨⟨u, hu⟩, Finset.mem_attach _ _, rfl⟩
    have ha_sz : 2 * a.size = Fintype.card W - 1 := by
      rw [toCTree_size', card_coe_finset]; exact hu_eq
    have hch_er : (children t').erase a =
        ((Tv.neighborFinset ⟨c, hvc⟩).attach.val.erase ⟨u, hu⟩).map fun w =>
          toCTree (Tv.induce (branch Tv ⟨c, hvc⟩ w.1 : Set {y : W | y ≠ v.1}))
            (branch_isTree hTv ((SimpleGraph.mem_neighborFinset Tv ⟨c, hvc⟩ w.1).mp w.2))
            ⟨w.1, mem_branch_self ((SimpleGraph.mem_neighborFinset Tv ⟨c, hvc⟩ w.1).mp w.2)⟩ := by
      have h1'' : children t' = (Tv.neighborFinset ⟨c, hvc⟩).attach.val.map fun w =>
          toCTree (Tv.induce (branch Tv ⟨c, hvc⟩ w.1 : Set {y : W | y ≠ v.1}))
            (branch_isTree hTv ((SimpleGraph.mem_neighborFinset Tv ⟨c, hvc⟩ w.1).mp w.2))
            ⟨w.1, mem_branch_self ((SimpleGraph.mem_neighborFinset Tv ⟨c, hvc⟩ w.1).mp w.2)⟩ := by
        rw [children_toCTree]
        exact map_attach_eq_of_eq (by ext x; simp) _ _ fun _ _ _ => rfl
      have hu_mem : (⟨u, hu⟩ : {w // w ∈ Tv.neighborFinset ⟨c, hvc⟩}) ∈ (Tv.neighborFinset ⟨c, hvc⟩).attach.val :=
        Finset.mem_attach _ _
      rw [h1'']
      have h2'' : (Tv.neighborFinset ⟨c, hvc⟩).attach.val.map (fun w =>
          toCTree (Tv.induce (branch Tv ⟨c, hvc⟩ w.1 : Set {y : W | y ≠ v.1}))
            (branch_isTree hTv ((SimpleGraph.mem_neighborFinset Tv ⟨c, hvc⟩ w.1).mp w.2))
            ⟨w.1, mem_branch_self ((SimpleGraph.mem_neighborFinset Tv ⟨c, hvc⟩ w.1).mp w.2)⟩) =
        a ::ₘ ((Tv.neighborFinset ⟨c, hvc⟩).attach.val.erase ⟨u, hu⟩).map (fun w =>
          toCTree (Tv.induce (branch Tv ⟨c, hvc⟩ w.1 : Set {y : W | y ≠ v.1}))
            (branch_isTree hTv ((SimpleGraph.mem_neighborFinset Tv ⟨c, hvc⟩ w.1).mp w.2))
            ⟨w.1, mem_branch_self ((SimpleGraph.mem_neighborFinset Tv ⟨c, hvc⟩ w.1).mp w.2)⟩) := by
        conv_lhs => rw [← Multiset.cons_erase hu_mem]
        rw [Multiset.map_cons]
      rw [h2'', Multiset.erase_cons_head]
    have hother_lt : ∀ b ∈ (children t').erase a, 2 * b.size < Fintype.card W - 1 := by
      intro b hb
      rw [hch_er] at hb
      obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.mp hb
      have hne : w ≠ ⟨u, hu⟩ := by
        have hnd : (Tv.neighborFinset ⟨c, hvc⟩).attach.val.Nodup := Finset.nodup _
        have hcons := (Multiset.cons_erase (Finset.mem_attach _ (⟨u, hu⟩ : {w // w ∈ Tv.neighborFinset ⟨c, hvc⟩}))).symm
        intro heq; exact (Multiset.nodup_cons.mp (hcons ▸ hnd)).1 (heq ▸ hw)
      have hne' : w.1 ≠ u := fun h => hne (Subtype.ext h)
      have hcw : Tv.Adj ⟨c, hvc⟩ w.1 := (SimpleGraph.mem_neighborFinset Tv ⟨c, hvc⟩ w.1).mp w.2
      have hsub := branch_subset_of_adj hTv hcu.symm hcw hne'
      have hlt_sub : branch Tv ⟨c, hvc⟩ w.1 ⊂ branch Tv u ⟨c, hvc⟩ :=
        Finset.ssubset_iff_subset_ne.mpr
          ⟨fun x hx => @Finset.mem_of_mem_erase _ (fun a b => Classical.propDecidable (a = b)) _ _ _ (hsub hx),
           fun heq => notMem_branch_self Tv ⟨c, hvc⟩ w.1 (heq.symm ▸ mem_branch_self hcu.symm)⟩
      have hle := Finset.card_lt_card hlt_sub
      rw [toCTree_size', card_coe_finset]
      omega
    rw [uniCard_of_unique_big ha_mem ha_sz hother_lt]
    congr 1
    -- Show `toCTree (Tv.induce (branch Tv u ⟨c, hvc⟩)) ⟨c, _⟩ = mkNode ((children t').erase a)`!
    congr 1
    rw [← mkNode_children (toCTree_isCanon' _ _ _)]
    congr 1
    rw [children_toCTree, hch_er]
    let Tu := Tv.induce (branch Tv u ⟨c, hvc⟩ : Set {y : W | y ≠ v.1})
    let eN : {w : (branch Tv u ⟨c, hvc⟩ : Set {y : W | y ≠ v.1}) // w ∈ Tu.neighborFinset ⟨⟨c, hvc⟩, mem_branch_self hcu.symm⟩} ≃
        {w : {w : {y : W | y ≠ v.1} // w ∈ Tv.neighborFinset ⟨c, hvc⟩} // w ≠ ⟨u, hu⟩} :=
      { toFun := fun w =>
          have hcw : Tv.Adj ⟨c, hvc⟩ w.1.1 :=
            (SimpleGraph.mem_neighborFinset Tu ⟨⟨c, hvc⟩, mem_branch_self hcu.symm⟩ w.1).mp w.2
          have hwu : w.1.1 ≠ u := fun h =>
            notMem_branch_self Tv u ⟨c, hvc⟩ (by have hw2 := Finset.mem_coe.mp w.1.2; rw [h] at hw2; exact hw2)
          ⟨⟨w.1.1, (SimpleGraph.mem_neighborFinset Tv ⟨c, hvc⟩ w.1.1).mpr hcw⟩, fun h => hwu (congrArg Subtype.val h)⟩
        invFun := fun w =>
          have hcw : Tv.Adj ⟨c, hvc⟩ w.1.1 := (SimpleGraph.mem_neighborFinset Tv ⟨c, hvc⟩ w.1.1).mp w.1.2
          have hwu : w.1.1 ≠ u := fun h => w.2 (Subtype.ext h)
          ⟨⟨w.1.1, branch_closed (mem_branch_self hcu.symm) hcw hwu⟩,
           (SimpleGraph.mem_neighborFinset Tu ⟨⟨c, hvc⟩, mem_branch_self hcu.symm⟩ _).mpr hcw⟩
        left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
        right_inv := fun _ => Subtype.ext (Subtype.ext rfl) }
    have hR : (Tv.neighborFinset ⟨c, hvc⟩).attach.val.erase ⟨u, hu⟩ =
        (Tu.neighborFinset ⟨⟨c, hvc⟩, mem_branch_self hcu.symm⟩).attach.val.map (fun w => (eN w).1) := by
      have h1'' : ((Tv.neighborFinset ⟨c, hvc⟩).attach.erase ⟨u, hu⟩).val =
          (Tv.neighborFinset ⟨c, hvc⟩).attach.val.erase ⟨u, hu⟩ := rfl
      rw [← h1'']
      have h2'' : (Tu.neighborFinset ⟨⟨c, hvc⟩, mem_branch_self hcu.symm⟩).attach.map
          ⟨fun w => (eN w).1, fun w₁ w₂ h => eN.injective (Subtype.ext h)⟩ =
          (Tv.neighborFinset ⟨c, hvc⟩).attach.erase ⟨u, hu⟩ := by
        ext w
        simp only [Finset.mem_map, Finset.mem_attach, true_and, Finset.mem_erase, and_true]
        constructor
        · rintro ⟨w', rfl⟩; exact (eN w').2
        · intro hne; exact ⟨eN.symm ⟨w, hne⟩, congrArg Subtype.val (eN.apply_symm_apply ⟨w, hne⟩)⟩
      rw [← h2'', Finset.map_val]; rfl
    rw [hR, Multiset.map_map]
    apply Multiset.map_congr rfl
    intro w _
    have hcw : Tv.Adj ⟨c, hvc⟩ w.1.1 :=
      (SimpleGraph.mem_neighborFinset Tu ⟨⟨c, hvc⟩, mem_branch_self hcu.symm⟩ w.1).mp w.2
    have hwu : w.1.1 ≠ u := fun h =>
      notMem_branch_self Tv u ⟨c, hvc⟩ (by have hw2 := Finset.mem_coe.mp w.1.2; rw [h] at hw2; exact hw2)
    have himg := branch_sub_induce_val hTv hcu.symm hcw hwu
    exact toCTree_induce_nested_eq _ (branch_isTree hTv hcw) himg _ _ rfl
  · -- `Tv` is unicentroidal with centroid `⟨c, hvc⟩`!
    push Not at hbig
    have hlt : ∀ u ∈ Tv.neighborFinset ⟨c, hvc⟩, 2 * (branch Tv ⟨c, hvc⟩ u).card < Fintype.card W - 1 := by
      intro u hu
      have h1' := hbr_le u hu
      have h2' := hbig u hu
      omega
    have hw_lt : 2 * weight Tv ⟨c, hvc⟩ < Fintype.card {y : W | y ≠ v.1} := by
      rw [hTv_card]
      obtain ⟨u, hu, hu_eq⟩ := exists_branch_card_eq_weight hTv (by omega) ⟨c, hvc⟩
      rw [← hu_eq]
      exact hlt u hu
    rw [cenSig_eq_uni hTv _ hw_lt]
    symm
    apply uniCard_of_all_lt
    intro a ha
    rw [children_toCTree] at ha
    obtain ⟨u, _, rfl⟩ := Multiset.mem_map.mp ha
    rw [toCTree_size', card_coe_finset]
    exact hlt u.1 u.2

/-- **Kelly's Theorem (1957):** Every finite tree on `|V| ≥ 5` vertices is uniquely determined up to
isomorphism by its vertex-deleted deck. -/
theorem kelly_trees {V : Type} [Fintype V] (hV : 5 ≤ Fintype.card V)
    (G H : SimpleGraph V)
    (hD : ∃ σ : V ≃ V, ∀ v : V,
      Nonempty ((G.induce {u : V | u ≠ v}) ≃g (H.induce {u : V | u ≠ σ v})))
    (hGc : G.Connected) (hHc : H.Connected) (hGa : G.IsAcyclic) :
    Nonempty (G ≃g H) := by
  obtain ⟨σ, hσ⟩ := hD
  obtain ⟨hGt, hHt, hdeg⟩ := kelly_trees_both hV G H σ hσ hGc hHc hGa
  have hnc_deg : ∀ v : V, (G.neighborSet v).ncard = (H.neighborSet (σ v)).ncard := by
    intro v; rw [← degree_eq_ncard, ← degree_eq_ncard]; exact hdeg v
  have hweight : ∀ v : V, weight G v = weight H (σ v) := by
    intro v
    obtain ⟨φ⟩ := hσ v
    exact (branchSizes_and_weight_of_card_iso hGt hHt φ).2
  have hld : leafDeck G hGt (by omega) = leafDeck H hHt (by omega) :=
    leafDeck_eq_of_sameDeck (by omega) hGt hHt σ hσ hdeg
  -- Split by Jordan's Centroid Dichotomy on `G`!
  rcases centroid_dichotomy hGt (by omega) with
    ⟨cG, hcG, hGuniq⟩ | ⟨c₁, c₂, hc_adj, hc1, hc2, hcw1, hcw2, hGuniq⟩
  · -- Unicentroidal case: `cH := σ cG` is the unique centroid of `H`!
    let cH := σ cG
    have hcH : 2 * weight H cH < Fintype.card V := by rw [← hweight cG]; exact hcG
    let tG := toCTree G hGt cG
    let tH := toCTree H hHt cH
    have htG_can : tG.IsCanon := toCTree_isCanon' G hGt cG
    have htH_can : tH.IsCanon := toCTree_isCanon' H hHt cH
    have htG_sz : tG.size = Fintype.card V := toCTree_size' G hGt cG
    have htH_sz : tH.size = Fintype.card V := toCTree_size' H hHt cH
    have hcenG : ∀ b ∈ children tG, 2 * b.size < Fintype.card V := by
      intro b hb
      rw [children_toCTree] at hb
      obtain ⟨u, _, rfl⟩ := Multiset.mem_map.mp hb
      rw [toCTree_size', card_coe_finset]
      have := branch_card_le_weight ((SimpleGraph.mem_neighborFinset G cG u.1).mp u.2)
      omega
    have hcenH : ∀ b ∈ children tH, 2 * b.size < Fintype.card V := by
      intro b hb
      rw [children_toCTree] at hb
      obtain ⟨u, _, rfl⟩ := Multiset.mem_map.mp hb
      rw [toCTree_size', card_coe_finset]
      have := branch_card_le_weight ((SimpleGraph.mem_neighborFinset H cH u.1).mp u.2)
      omega
    have hbsz : (children tG).map CTree.size = (children tH).map CTree.size := by
      rw [toCTree_children_sizes G hGt cG, toCTree_children_sizes H hHt cH]
      obtain ⟨φ⟩ := hσ cG
      exact (branchSizes_and_weight_of_card_iso hGt hHt φ).1
    -- Helper: `(t.rootDeg = 2 ∧ ∀ b ∈ children t, b.IsPath) ↔ ∀ x, (T.neighborSet x).ncard ≤ 2`
    have hpath_uni : ∀ {T : SimpleGraph V} (hT : T.IsTree) {c : V}, 2 * weight T c < Fintype.card V →
        (((toCTree T hT c).rootDeg = 2 ∧ ∀ b ∈ children (toCTree T hT c), b.IsPath) ↔
          ∀ x : V, (T.neighborSet x).ncard ≤ 2) := by
      intro T hT c hc
      constructor
      · rintro ⟨hd2, hall⟩ x
        by_cases hxc : x = c
        · rw [hxc, ← degree_eq_ncard, ← toCTree_rootDeg T hT c, hd2]
        · obtain ⟨u, hu, hxu⟩ := mem_branch_of_ne hT hxc
          have hcu : T.Adj c u := (SimpleGraph.mem_neighborFinset T c u).mp hu
          have hb_mem : toCTree (T.induce (branch T c u : Set V)) (branch_isTree hT hcu) ⟨u, mem_branch_self hcu⟩ ∈
              children (toCTree T hT c) := by
            rw [children_toCTree]
            exact Multiset.mem_map.mpr ⟨⟨u, hu⟩, Finset.mem_attach _ _, rfl⟩
          have hp := (toCTree_isPath_iff _ rfl _ _ _).mp (hall _ hb_mem)
          have hd := ncard_neighborSet_branch hT hcu ⟨x, hxu⟩
          dsimp only at hd
          by_cases hxu' : x = u
          · subst hxu'; simp only [↓reduceIte] at hd; have := hp.1; omega
          · rw [if_neg hxu', add_zero] at hd; have := hp.2 ⟨x, hxu⟩; omega
      · intro hall
        have hc_ge2 : 2 ≤ (toCTree T hT c).rootDeg := by
          rw [toCTree_rootDeg, degree_eq_ncard]
          by_contra hlt
          have h1 : (T.neighborSet c).ncard = 1 := by
            have hpos : 0 < (T.neighborSet c).ncard := by
              have hne : ∃ y : V, y ≠ c := by
                obtain ⟨y, hy⟩ := Finset.card_pos.mp
                  (by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]; omega :
                    0 < (Finset.univ.erase c).card)
                exact ⟨y, (Finset.mem_erase.mp hy).1⟩
              obtain ⟨y, hy⟩ := hne
              obtain ⟨p⟩ := hT.connected.preconnected c y
              cases p with
              | nil => exact absurd rfl hy
              | @cons _ m _ hm _ => exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨m, hm⟩
            omega
          have hdeg1 : T.degree c = 1 := by rw [degree_eq_ncard]; exact h1
          rw [← SimpleGraph.card_neighborFinset_eq_degree] at hdeg1
          obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hdeg1
          have hsum := sum_branch_card hT c
          rw [hu, Finset.sum_singleton] at hsum
          have hcu : T.Adj c u := (SimpleGraph.mem_neighborFinset T c u).mp (hu ▸ Finset.mem_singleton_self u)
          have := branch_card_le_weight hcu
          omega
        refine ⟨by have := hall c; rw [toCTree_rootDeg, degree_eq_ncard] at hc_ge2 ⊢; omega, fun b hb => ?_⟩
        rw [children_toCTree] at hb
        obtain ⟨u, _, rfl⟩ := Multiset.mem_map.mp hb
        have hcu : T.Adj c u.1 := (SimpleGraph.mem_neighborFinset T c u.1).mp u.2
        rw [toCTree_isPath_iff _ rfl]
        refine ⟨?_, fun x => ?_⟩
        · have hd := ncard_neighborSet_branch hT hcu ⟨u.1, mem_branch_self hcu⟩
          dsimp only at hd; rw [if_pos rfl] at hd
          have := hall u.1; omega
        · have hd := ncard_neighborSet_branch hT hcu x
          have := hall x.1
          by_cases hxu : x.1 = u.1
          · rw [if_pos hxu] at hd; omega
          · rw [if_neg hxu] at hd; omega
    have hteq : tG = tH := by
      by_cases hpathG : ∀ x : V, (G.neighborSet x).ncard ≤ 2
      · have hpathH : ∀ y : V, (H.neighborSet y).ncard ≤ 2 := fun y => by
          rw [← σ.apply_symm_apply y, ← hnc_deg]; exact hpathG (σ.symm y)
        obtain ⟨hdG, hpG⟩ := (hpath_uni hGt hcG).mpr hpathG
        obtain ⟨hdH, hpH⟩ := (hpath_uni hHt hcH).mpr hpathH
        have hdG' : tG.rootDeg = 2 := hdG
        have hdH' : tH.rootDeg = 2 := hdH
        -- Both `children tG` and `children tH` have card 2, same sizes, all `IsPath` → equal!
        obtain ⟨a₁, b₁, hchG⟩ : ∃ a₁ b₁, children tG = mpair a₁ b₁ := by
          obtain ⟨a₁, ha₁⟩ := Multiset.card_pos_iff_exists_mem.mp (by change 0 < tG.rootDeg; omega)
          have her1 : ((children tG).erase a₁).card = 1 := by
            rw [Multiset.card_erase_of_mem ha₁, Nat.pred_eq_sub_one]; change tG.rootDeg - 1 = 1; omega
          obtain ⟨b₁, hb₁⟩ := Multiset.card_eq_one.mp her1
          exact ⟨a₁, b₁, by rw [← Multiset.cons_erase ha₁, hb₁]; rfl⟩
        obtain ⟨a₂, b₂, hchH⟩ : ∃ a₂ b₂, children tH = mpair a₂ b₂ := by
          obtain ⟨a₂, ha₂⟩ := Multiset.card_pos_iff_exists_mem.mp (by change 0 < tH.rootDeg; omega)
          have her1 : ((children tH).erase a₂).card = 1 := by
            rw [Multiset.card_erase_of_mem ha₂, Nat.pred_eq_sub_one]; change tH.rootDeg - 1 = 1; omega
          obtain ⟨b₂, hb₂⟩ := Multiset.card_eq_one.mp her1
          exact ⟨a₂, b₂, by rw [← Multiset.cons_erase ha₂, hb₂]; rfl⟩
        have ha1_m : a₁ ∈ children tG := by rw [hchG]; simp
        have hb1_m : b₁ ∈ children tG := by rw [hchG]; simp
        have ha2_m : a₂ ∈ children tH := by rw [hchH]; simp
        have hb2_m : b₂ ∈ children tH := by rw [hchH]; simp
        have hsz_sumG : a₁.size + b₁.size = Fintype.card V - 1 := by
          rw [size_eq_children, hchG] at htG_sz; simp [mpair] at htG_sz; omega
        have hsz_sumH : a₂.size + b₂.size = Fintype.card V - 1 := by
          rw [size_eq_children, hchH] at htH_sz; simp [mpair] at htH_sz; omega
        have h1_eq : a₁.size = a₂.size := by
          have := hcenG a₁ ha1_m; have := hcenG b₁ hb1_m
          have := hcenH a₂ ha2_m; have := hcenH b₂ hb2_m; omega
        have h2_eq : b₁.size = b₂.size := by omega
        have heqa := isPath_unique (isCanon_child htG_can ha1_m) (isCanon_child htH_can ha2_m)
          (hpG a₁ ha1_m) (hpH a₂ ha2_m) h1_eq
        have heqb := isPath_unique (isCanon_child htG_can hb1_m) (isCanon_child htH_can hb2_m)
          (hpG b₁ hb1_m) (hpH b₂ hb2_m) h2_eq
        rw [← mkNode_children htG_can, ← mkNode_children htH_can, hchG, hchH, heqa, heqb]
      · have hpathH : ¬ ∀ y : V, (H.neighborSet y).ncard ≤ 2 := fun hh =>
          hpathG fun x => by rw [hnc_deg x]; exact hh (σ x)
        have hdeck : uniDeck (Fintype.card V) tG = uniDeck (Fintype.card V) tH := by
          rw [← leafDeck_eq_uniDeck hGt hV hcG, ← leafDeck_eq_uniDeck hHt hV hcH, hld]
        exact uni_reconstruct hV htG_can htH_can htG_sz htH_sz hcenG hcenH hbsz
          (mt (hpath_uni hGt hcG).mp hpathG) (mt (hpath_uni hHt hcH).mp hpathH) hdeck
    obtain ⟨φ, _⟩ := iso_of_toCTree_eq' hGt hHt cG cH hteq
    exact ⟨φ⟩
  · -- Bicentroidal case: `H` is also bicentroidal!
    rcases centroid_dichotomy hHt (by omega) with
      ⟨cH, hcH, _⟩ | ⟨d₁, d₂, hd_adj, hd1, hd2, _, _, _⟩
    · exfalso
      have hw : 2 * weight G (σ.symm cH) < Fintype.card V := by
        have := hweight (σ.symm cH); rw [σ.apply_symm_apply] at this; omega
      by_cases h1' : σ.symm cH = c₁
      · rw [h1'] at hw; omega
      · by_cases h2' : σ.symm cH = c₂
        · rw [h2'] at hw; omega
        · have := hGuniq (σ.symm cH) h1' h2'; omega
    · let AG := toCTree (G.induce (branch G c₂ c₁ : Set V)) (branch_isTree hGt hc_adj.symm) ⟨c₁, mem_branch_self hc_adj.symm⟩
      let BG := toCTree (G.induce (branch G c₁ c₂ : Set V)) (branch_isTree hGt hc_adj) ⟨c₂, mem_branch_self hc_adj⟩
      let AH := toCTree (H.induce (branch H d₂ d₁ : Set V)) (branch_isTree hHt hd_adj.symm) ⟨d₁, mem_branch_self hd_adj.symm⟩
      let BH := toCTree (H.induce (branch H d₁ d₂ : Set V)) (branch_isTree hHt hd_adj) ⟨d₂, mem_branch_self hd_adj⟩
      let k := (branch G c₂ c₁).card
      have hk3 : 3 ≤ k := by omega
      have hAG_can := toCTree_isCanon' _ (branch_isTree hGt hc_adj.symm) ⟨c₁, mem_branch_self hc_adj.symm⟩
      have hBG_can := toCTree_isCanon' _ (branch_isTree hGt hc_adj) ⟨c₂, mem_branch_self hc_adj⟩
      have hAH_can := toCTree_isCanon' _ (branch_isTree hHt hd_adj.symm) ⟨d₁, mem_branch_self hd_adj.symm⟩
      have hBH_can := toCTree_isCanon' _ (branch_isTree hHt hd_adj) ⟨d₂, mem_branch_self hd_adj⟩
      have hAG_sz : AG.size = k := by rw [toCTree_size', card_coe_finset]
      have hBG_sz : BG.size = k := by rw [toCTree_size', card_coe_finset]; omega
      have hAH_sz : AH.size = k := by rw [toCTree_size', card_coe_finset]; omega
      have hBH_sz : BH.size = k := by rw [toCTree_size', card_coe_finset]; omega
      -- Helper: `A.IsPath ∧ B.IsPath ↔ ∀ x, (T.neighborSet x).ncard ≤ 2`
      have hpath_bi : ∀ {T : SimpleGraph V} (hT : T.IsTree) {u v : V} (huv : T.Adj u v),
          ((toCTree (T.induce (branch T v u : Set V)) (branch_isTree hT huv.symm) ⟨u, mem_branch_self huv.symm⟩).IsPath ∧
           (toCTree (T.induce (branch T u v : Set V)) (branch_isTree hT huv) ⟨v, mem_branch_self huv⟩).IsPath) ↔
            ∀ x : V, (T.neighborSet x).ncard ≤ 2 := by
        intro T hT u v huv
        rw [toCTree_isPath_iff _ rfl, toCTree_isPath_iff _ rfl]
        obtain ⟨_, hunion⟩ := branch_edge_compl hT huv
        constructor
        · rintro ⟨⟨hdu, hallu⟩, ⟨hdv, hallv⟩⟩ x
          have hx := Finset.mem_union.mp (hunion ▸ Finset.mem_univ x)
          rcases hx with hxv | hxu
          · have hd := ncard_neighborSet_branch hT huv ⟨x, hxv⟩
            dsimp only at hd
            by_cases h : x = v
            · subst h; simp only [↓reduceIte] at hd; omega
            · rw [if_neg h, add_zero] at hd; have := hallv ⟨x, hxv⟩; omega
          · have hd := ncard_neighborSet_branch hT huv.symm ⟨x, hxu⟩
            dsimp only at hd
            by_cases h : x = u
            · subst h; simp only [↓reduceIte] at hd; omega
            · rw [if_neg h, add_zero] at hd; have := hallu ⟨x, hxu⟩; omega
        · intro hall
          refine ⟨⟨?_, fun x => ?_⟩, ⟨?_, fun x => ?_⟩⟩
          · have hd := ncard_neighborSet_branch hT huv.symm ⟨u, mem_branch_self huv.symm⟩
            dsimp only at hd; rw [if_pos rfl] at hd; have := hall u; omega
          · have hd := ncard_neighborSet_branch hT huv.symm x
            have := hall x.1
            by_cases h : x.1 = u
            · rw [if_pos h] at hd; omega
            · rw [if_neg h] at hd; omega
          · have hd := ncard_neighborSet_branch hT huv ⟨v, mem_branch_self huv⟩
            dsimp only at hd; rw [if_pos rfl] at hd; have := hall v; omega
          · have hd := ncard_neighborSet_branch hT huv x
            have := hall x.1
            by_cases h : x.1 = v
            · rw [if_pos h] at hd; omega
            · rw [if_neg h] at hd; omega
      have hpair : mpair AG BG = mpair AH BH := by
        by_cases hpathG : ∀ x : V, (G.neighborSet x).ncard ≤ 2
        · have hpathH : ∀ y : V, (H.neighborSet y).ncard ≤ 2 := fun y => by
            rw [← σ.apply_symm_apply y, ← hnc_deg]; exact hpathG (σ.symm y)
          obtain ⟨hpAG, hpBG⟩ := (hpath_bi hGt hc_adj).mpr hpathG
          obtain ⟨hpAH, hpBH⟩ := (hpath_bi hHt hd_adj).mpr hpathH
          have heqA := isPath_unique hAG_can hAH_can hpAG hpAH (hAG_sz.trans hAH_sz.symm)
          have heqB := isPath_unique hBG_can hBH_can hpBG hpBH (hBG_sz.trans hBH_sz.symm)
          exact congrArg₂ mpair heqA heqB
        · have hpathH : ¬ ∀ y : V, (H.neighborSet y).ncard ≤ 2 := fun hh =>
            hpathG fun x => by rw [hnc_deg x]; exact hh (σ x)
          have hdeck : biDeck AG BG = biDeck AH BH := by
            rw [← leafDeck_eq_biDeck hGt hV hc_adj hc1 hc2, ← leafDeck_eq_biDeck hHt hV hd_adj hd1 hd2, hld]
          exact bi_reconstruct hk3 hAG_can hBG_can hAH_can hBH_can hAG_sz hBG_sz hAH_sz hBH_sz
            (mt (hpath_bi hGt hc_adj).mp hpathG) (mt (hpath_bi hHt hd_adj).mp hpathH) hdeck
      have hAG_mem : AG ∈ mpair AH BH := by rw [← hpair]; simp
      rw [mem_mpair] at hAG_mem
      rcases hAG_mem with h1' | h1'
      · have h2' : BG = BH := by simpa [mpair, h1'] using hpair
        exact iso_of_bi_eq hGt hHt hc_adj hd_adj h1' h2'
      · have h2' : BG = AH := by
          have hpair' : mpair AG BG = mpair BH AH := hpair.trans (mpair_comm AH BH)
          simpa [mpair, h1'] using hpair'
        exact iso_of_bi_eq hGt hHt hc_adj hd_adj.symm h1' h2'

end FinalBridge
end Kelly


theorem OMA.solution : OMA.R_mse_23945_R1_H2_R1.H1 := by
  intro V _ hV G H _ _ hD hGc hHc _ _ hGa
  exact Kelly.kelly_trees hV G H hD hGc hHc hGa
