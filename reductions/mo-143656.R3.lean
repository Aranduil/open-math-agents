import OMAStatements.S_mo_143656

/-!
# A kernel indexed by the deficiency of two matchings

Credit: @grosslynne397-ai
Source: https://mathoverflow.net/questions/143656 (Gordon Royle)
Source: https://lefttosolve.com/p/mo-143656 (large matching pairs also discussed by @zebramaster)

Reserve two colors for disjoint sets M and N that are matchings in all
three coordinates. Write d = (k - |M|) + (k - |N|). In each coordinate
the heavy residual fibers (size at least three) together contain at
most 3d vertices. Each vertex in a residual set of minimum degree four
belongs to such a fiber in at least one coordinate. Consequently every
such set has at most 9d vertices. Coloring these sets suffices, by
restoring low-degree vertices one at a time. Two perfect matchings
therefore suffice unconditionally.

For d = 1 the only test left is H1, a fixed finite problem on at most
nine vertices and at most nine labels per coordinate. H2 asks for two
matchings with colorable small cores when the minimum deficiency is at
least two. No enumeration or conclusion for H1 or H2 is assumed here.
-/

namespace OMA.R_mo_143656_R3

open Finset

section Greedy

variable {V : Type} [DecidableEq V] {W : Type} [DecidableEq W]

/-- Color a residual set by peeling vertices of degree less than four.
The hypothesis tests only sets of minimum degree at least four. -/
theorem peel (L : Fin 3 → V → W) (S : Finset V)
    (hard : ∀ T ⊆ S, T.Nonempty →
      (∀ v ∈ T, 4 ≤ (T.filter (fun w => v ≠ w ∧ ∃ i, L i v = L i w)).card) →
      ∃ c : V → Fin 4, ∀ v ∈ T, ∀ w ∈ T, v ≠ w → ∀ i, L i v = L i w → c v ≠ c w) :
    ∃ c : V → Fin 4, ∀ v ∈ S, ∀ w ∈ S, v ≠ w → ∀ i, L i v = L i w → c v ≠ c w := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | ne
    · exact ⟨fun _ => 0,by simp⟩
    by_cases h : ∀ v ∈ S, 4 ≤ (S.filter (fun w => v ≠ w ∧ ∃ i, L i v = L i w)).card
    · exact hard S Subset.rfl ne h
    push Not at h
    obtain ⟨x,hx,small⟩ := h
    obtain ⟨c,hc⟩ := ih (S.erase x) (erase_ssubset hx)
      (fun T ht => hard T (ht.trans (erase_subset _ _)))
    let R := S.filter (fun w => x ≠ w ∧ ∃ i, L i x = L i w)
    have missing : ∃ d : Fin 4, d ∉ R.image c := by
      by_contra! full
      have hsub : univ ⊆ R.image c := fun i _ => full i
      have lim := (card_le_card hsub).trans card_image_le
      rw [card_univ,Fintype.card_fin] at lim
      exact small.not_ge lim
    obtain ⟨d,hd⟩ := missing
    have good (y) (hy : y ∈ S) (ne : x ≠ y) (i) (e : L i x = L i y) : d ≠ c y :=
      fun he => hd (mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,ne,i,e⟩,he.symm⟩)
    refine ⟨fun v => if v = x then d else c v,?_⟩
    intro v hv w hw ne i e
    by_cases vx : v = x
    · subst v
      simpa [ne.symm] using good w hw ne i e
    by_cases wx : w = x
    · subst w
      simpa [vx] using (good v hv ne.symm i e.symm).symm
    simpa only [if_neg vx,if_neg wx] using
      hc v (mem_erase.mpr ⟨vx,hv⟩) w (mem_erase.mpr ⟨wx,hw⟩) ne i e

end Greedy

section Bounds

variable {k : ℕ} {L : Fin 3 → Fin (4*k) → Fin k}
  {M N T : Finset (Fin (4*k))}

private lemma capacity (size : ∀ i a, Nat.card {v // L i v = a} = 4)
    (mn : Disjoint M N) (tm : Disjoint T M) (tn : Disjoint T N)
    (i : Fin 3) (a : Fin k) :
    (T.filter (fun v => L i v = a)).card +
      (if a ∈ M.image (L i) then 1 else 0) + (if a ∈ N.image (L i) then 1 else 0) ≤ 4 := by
  let F (S : Finset (Fin (4*k))) := S.filter (fun v => L i v = a)
  have picked (S : Finset (Fin (4*k))) :
      (if a ∈ S.image (L i) then 1 else 0) ≤ (F S).card := by
    split
    · next h =>
      obtain ⟨x,hx,e⟩ := mem_image.mp h
      exact card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,e⟩⟩
    · omega
  have lower : (F T ∪ F M) ∪ F N ⊆ F univ := by
    intro v hv
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rcases mem_union.mp hv with h | h
    · rcases mem_union.mp h with h' | h' <;> exact (mem_filter.mp h').2
    · exact (mem_filter.mp h).2
  have dis (P Q : Finset (Fin (4*k))) (h : Disjoint P Q) : Disjoint (F P) (F Q) :=
    h.mono (filter_subset _ _) (filter_subset _ _)
  have upper := card_le_card lower
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨dis _ _ tn,dis _ _ mn⟩),
    card_union_of_disjoint (dis _ _ tm)] at upper
  have full : (F univ).card = 4 := by
    simpa only [Nat.card_eq_fintype_card,Fintype.card_subtype] using size i a
  rw [full] at upper
  exact le_trans (Nat.add_le_add (Nat.add_le_add_left (picked M) _) (picked N)) upper

private lemma weight_bound (size : ∀ i a, Nat.card {v // L i v = a} = 4)
    (mn : Disjoint M N) (tm : Disjoint T M) (tn : Disjoint T N)
    (m : ∀ i, Set.InjOn (L i) M) (n : ∀ i, Set.InjOn (L i) N)
    (i : Fin 3) (f : Fin k → ℕ)
    (small : ∀ a, let r := (T.filter (fun v => L i v = a)).card
      (r ≤ 2 → f a = 0) ∧ (r = 3 → f a ≤ 3) ∧ (r = 4 → f a ≤ 6)) :
    (∑ a, f a) ≤ 3 * ((k-M.card) + (k-N.card)) := by
  let p (S : Finset (Fin (4*k))) (a : Fin k) := if a ∈ S.image (L i) then 0 else (3 : ℕ)
  have total (S : Finset (Fin (4*k))) (h : Set.InjOn (L i) S) :
      ∑ a, p S a = 3 * (k-S.card) := by
    have eq : ∑ a, p S a = ∑ _a ∈ (S.image (L i))ᶜ, (3 : ℕ) := by
      have hset : (S.image (L i))ᶜ = univ.filter (fun a => a ∉ S.image (L i)) := by
        ext; simp
      rw [hset,sum_filter]
      exact sum_congr rfl (fun a _ => by by_cases z : a ∈ S.image (L i) <;> simp only [p,z,not_true_eq_false,not_false_eq_true,ite_true,ite_false])
    rw [eq,sum_const,card_compl,card_image_iff.mpr h,Fintype.card_fin,smul_eq_mul,mul_comm]
  rw [mul_add,← total M (m i),← total N (n i),← sum_add_distrib]
  refine sum_le_sum (fun a _ => ?_)
  have le := capacity size mn tm tn i a
  have h := small a
  dsimp only at h
  unfold p
  split_ifs at * <;> omega


/-- A minimum-degree-four residual can use only heavy vertices. Each layer
contributes at most 3d of them, charging a fiber to its missing labels. -/
theorem kernel_size (size : ∀ i a, Nat.card {v // L i v = a} = 4)
    (mn : Disjoint M N) (tm : Disjoint T M) (tn : Disjoint T N)
    (m : ∀ i, Set.InjOn (L i) M) (n : ∀ i, Set.InjOn (L i) N)
    (deg : ∀ v ∈ T, 4 ≤ (T.filter (fun w => v ≠ w ∧ ∃ i, L i v = L i w)).card) :
    T.card ≤ 9 * ((k-M.card)+(k-N.card)) := by
  classical
  let f (i : Fin 3) (a : Fin k) := T.filter (fun v => L i v = a)
  let B (i : Fin 3) := T.filter (fun v => 3 ≤ (f i (L i v)).card)
  have covered : T ⊆ univ.biUnion B := by
    intro v hv
    by_contra out
    let A (i : Fin 3) := (f i (L i v)).erase v
    have one (i : Fin 3) : (A i).card ≤ 1 := by
      have small : (f i (L i v)).card < 3 :=
        lt_of_not_ge (fun h => out (mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨hv,h⟩⟩))
      have mem : v ∈ f i (L i v) := mem_filter.mpr ⟨hv,rfl⟩
      unfold A
      rw [card_erase_of_mem mem]
      omega
    have sub : T.filter (fun w => v ≠ w ∧ ∃ i, L i v = L i w) ⊆ univ.biUnion A := by
      intro w hw
      obtain ⟨h,ne,i,eq⟩ := mem_filter.mp hw
      exact mem_biUnion.mpr ⟨i,mem_univ _,mem_erase.mpr ⟨ne.symm,mem_filter.mpr ⟨h,eq.symm⟩⟩⟩
    have lim := (deg v hv).trans ((card_le_card sub).trans card_biUnion_le)
    have h' := lim.trans (sum_le_sum (s := univ) fun i _ => one i)
    simp at h'
  have budget (i : Fin 3) : (B i).card ≤ 3 * ((k-M.card)+(k-N.card)) := by
    let cost (a : Fin k) := if 3 ≤ (f i a).card then (f i a).card else 0
    have bound : (∑ a, cost a) ≤ 3 * ((k-M.card)+(k-N.card)) := by
      apply weight_bound size mn tm tn m n i
      intro a
      dsimp [cost,f]
      split <;> omega
    have eq : ∑ a, cost a = ∑ _v ∈ T, (if 3 ≤ (f i (L i _v)).card then 1 else (0:ℕ)) := by
      rw [← sum_fiberwise_of_maps_to (s := T) (t := univ) (g := L i)
        (fun _ _ => mem_univ _)]
      refine sum_congr rfl ?_
      intro a _
      change cost a = ∑ v ∈ f i a, _
      calc
        _ = ∑ _v ∈ f i a, (if 3 ≤ (f i a).card then 1 else (0:ℕ)) := by
          unfold cost
          by_cases h : 3 ≤ (f i a).card <;> simp [h]
        _ = _ := sum_congr rfl (fun v hv => by rw [(mem_filter.mp hv).2])
    rw [eq,← sum_filter] at bound
    simpa [B] using bound
  have h := ((card_le_card covered).trans card_biUnion_le).trans
    (sum_le_sum (s := univ) fun i _ => budget i)
  simpa [sum_const,smul_eq_mul,← Nat.mul_assoc] using h

/-- A nonempty core with minimum degree four has at least five vertices. -/
private lemma lower_size (ne : T.Nonempty)
    (deg : ∀ v ∈ T, 4 ≤ (T.filter (fun w => v ≠ w ∧ ∃ i, L i v = L i w)).card) :
    5 ≤ T.card := by
  obtain ⟨v,hv⟩ := ne
  have sub : T.filter (fun w => v ≠ w ∧ ∃ i, L i v = L i w) ⊆ T.erase v := by
    intro w hw
    obtain ⟨h,ne',_⟩ := mem_filter.mp hw
    exact mem_erase.mpr ⟨ne'.symm,h⟩
  have h := (deg v hv).trans (card_le_card sub)
  rw [card_erase_of_mem hv] at h
  omega

/-- Spend four colors on the residual rows and two on their complement. -/
private theorem combine (mn : Disjoint M N)
    (m : ∀ i, Set.InjOn (L i) M) (n : ∀ i, Set.InjOn (L i) N)
    (c : Fin (4*k) → Fin 4)
    (hc : ∀ v ∈ (M ∪ N)ᶜ, ∀ w ∈ (M ∪ N)ᶜ, v ≠ w → ∀ i, L i v = L i w → c v ≠ c w) :
    ∃ col : Fin (4*k) → Fin 6, ∀ i v w, v ≠ w → L i v = L i w → col v ≠ col w := by
  let col (v) : Fin 6 := if v ∈ M then 4 else if v ∈ N then 5 else ⟨(c v).val,by omega⟩
  have cm (v) : col v = 4 ↔ v ∈ M := by
    by_cases h : v ∈ M
    · simp [h,col]
    · by_cases h2 : v ∈ N <;> simp [col,h,h2,Fin.ext_iff] <;> omega
  have cn (v) : col v = 5 ↔ v ∈ N := by
    by_cases h : v ∈ M
    · have he : v ∉ N := disjoint_left.mp mn h
      simp [col,h,he]
    · by_cases h2 : v ∈ N <;> simp [col,h,h2,Fin.ext_iff] <;> omega
  refine ⟨col,?_⟩
  intro i v w ne eq same
  have ma : v ∈ M ↔ w ∈ M := by rw [← cm,← cm,same]
  have na : v ∈ N ↔ w ∈ N := by rw [← cn,← cn,same]
  by_cases vm : v ∈ M
  · exact ne (m i vm (ma.mp vm) eq)
  by_cases vn : v ∈ N
  · exact ne (n i vn (na.mp vn) eq)
  have wm := mt ma.mpr vm
  have wn := mt na.mpr vn
  apply hc v (by simp [vm,vn]) w (by simp [wm,wn]) ne i eq
  simp only [col,if_neg vm,if_neg vn,if_neg wm,if_neg wn] at same
  exact Fin.ext (congrArg (fun z : Fin 6 => z.val) same)

end Bounds

section Test

variable {k : ℕ} {L : Fin 3 → Fin (4*k) → Fin k}
  {M N T : Finset (Fin (4*k))}

private lemma single_exception (size : ∀ i a, Nat.card {v // L i v = a} = 4)
    (mn : Disjoint M N) (tm : Disjoint T M) (tn : Disjoint T N)
    (m : ∀ i, Set.InjOn (L i) M) (n : ∀ i, Set.InjOn (L i) N)
    (miss : (k-M.card)+(k-N.card) ≤ 1) (i : Fin 3) :
    let f (a : Fin k) := (T.filter (fun v => L i v = a)).card
    (∀ a, f a ≤ 3) ∧ (∀ a b, 3 ≤ f a → 3 ≤ f b → a = b) := by
  intro f
  let P := (M.image (L i))ᶜ
  let Q := (N.image (L i))ᶜ
  have hp : P.card = k-M.card := by
    rw [show P = (M.image (L i))ᶜ from rfl,card_compl,card_image_iff.mpr (m i),Fintype.card_fin]
  have hq : Q.card = k-N.card := by
    rw [show Q = (N.image (L i))ᶜ from rfl,card_compl,card_image_iff.mpr (n i),Fintype.card_fin]
  have one : (P ∪ Q).card ≤ 1 := (card_union_le _ _).trans (by omega)
  have heavy (a) (ha : 3 ≤ f a) : a ∈ P ∪ Q := by
    have bound := capacity size mn tm tn i a
    by_contra out
    have pa : a ∈ M.image (L i) := by
      by_contra h
      exact out (mem_union_left _ (mem_compl.mpr h))
    have qa : a ∈ N.image (L i) := by
      by_contra h
      exact out (mem_union_right _ (mem_compl.mpr h))
    rw [if_pos pa,if_pos qa] at bound
    unfold f at ha
    omega
  refine ⟨?_,fun a b ha hb => card_le_one.mp one a (heavy a ha) b (heavy b hb)⟩
  intro a
  have bound := capacity size mn tm tn i a
  have some : a ∈ M.image (L i) ∨ a ∈ N.image (L i) := by
    by_contra! h
    have p := card_pos.mpr (show P.Nonempty from ⟨a,mem_compl.mpr h.1⟩)
    have q := card_pos.mpr (show Q.Nonempty from ⟨a,mem_compl.mpr h.2⟩)
    omega
  unfold f
  rcases some with h | h <;> rw [if_pos h] at bound <;> omega

end Test

section Apply

variable {k : ℕ} {L : Fin 3 → Fin (4*k) → Fin k}
  {M N T : Finset (Fin (4*k))}

/-- Only finitely many tables. Each coordinate has at most one label
of multiplicity three, and all remaining labels occur at most twice. -/
def H1 : Prop :=
  ∀ n : ℕ, 5 ≤ n → n ≤ 9 → ∀ K : Fin 3 → Fin n → Fin n,
    Function.Injective (fun v i => K i v) →
    (∀ i, let count (v) := (univ.filter (fun w => K i w = K i v)).card
      (∀ v, count v ≤ 3) ∧ (∀ v w, 3 ≤ count v → 3 ≤ count w → K i v = K i w)) →
    ∃ c : Fin n → Fin 4, ∀ i v w, v ≠ w → K i v = K i w → c v ≠ c w

/-- When every pair of disjoint matchings misses at least two labels
in total per layer, find a pair for which the small residual tests pass. -/
def H2 : Prop :=
  ∀ (k : ℕ) (L : Fin 3 → Fin (4*k) → Fin k),
    (∀ i a, Nat.card {v // L i v = a} = 4) →
    Function.Injective (fun v i => L i v) →
    (∀ M N : Finset (Fin (4*k)), Disjoint M N →
      (∀ i, Set.InjOn (L i) M) → (∀ i, Set.InjOn (L i) N) →
      2 ≤ (k-M.card) + (k-N.card)) →
    ∃ M N : Finset (Fin (4*k)), Disjoint M N ∧
      (∀ i, Set.InjOn (L i) M) ∧ (∀ i, Set.InjOn (L i) N) ∧
      ∀ T ⊆ (M ∪ N)ᶜ, 5 ≤ T.card → T.card ≤ 9 * ((k-M.card)+(k-N.card)) →
      (∀ v ∈ T, 4 ≤ (T.filter (fun w => v ≠ w ∧ ∃ i, L i v = L i w)).card) →
      ∃ c : Fin (4*k) → Fin 4, ∀ v ∈ T, ∀ w ∈ T, v ≠ w → ∀ i, L i v = L i w → c v ≠ c w

/-- Relabel the points and the nonempty fibers independently. No
dependency on k remains in the finite subproblem. -/
theorem compress (check : H1) (size : ∀ i a, Nat.card {v // L i v = a} = 4)
    (inj : Function.Injective (fun v i => L i v))
    (mn : Disjoint M N) (tm : Disjoint T M) (tn : Disjoint T N)
    (m : ∀ i, Set.InjOn (L i) M) (n : ∀ i, Set.InjOn (L i) N)
    (miss : (k-M.card)+(k-N.card) ≤ 1) (lo : 5 ≤ T.card) (hi : T.card ≤ 9) :
    ∃ c : Fin (4*k) → Fin 4, ∀ v ∈ T, ∀ w ∈ T, v ≠ w → ∀ i, L i v = L i w → c v ≠ c w := by
  classical
  let e := T.equivFin
  let z (v : Fin T.card) := (e.symm v).val
  have iz : Function.Injective z := Subtype.val_injective.comp e.symm.injective
  let f (i : Fin 3) (v : Fin T.card) := L i (z v)
  let : Nonempty (Fin T.card) := ⟨⟨0,by omega⟩⟩
  let K (i : Fin 3) (v : Fin T.card) := Function.invFun (f i) (f i v)
  have same (i v w) : K i v = K i w ↔ L i (z v) = L i (z w) := by
    constructor
    · intro eq
      have h := congrArg (f i) eq
      unfold K at h
      have hh (u) : f i (Function.invFun (f i) (f i u)) = f i u := Function.invFun_eq ⟨u,rfl⟩
      rw [hh v,hh w] at h
      exact h
    · exact fun h => congrArg (Function.invFun (f i)) h
  have unique : Function.Injective (fun v i => K i v) := by
    intro v w eq
    exact iz (inj (funext fun i => (same i v w).mp (congrFun eq i)))
  have le (i v) : (univ.filter (fun u => K i u = K i v)).card ≤
      (T.filter (fun x => L i x = L i (z v))).card := by
    rw [← card_image_of_injective _ iz]
    apply card_le_card
    intro x hx
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    exact mem_filter.mpr ⟨(e.symm u).property,(same _ _ _).mp (mem_filter.mp hu).2⟩
  obtain ⟨c,good⟩ := check _ lo hi K unique (by
    intro i
    have h := single_exception size mn tm tn m n miss i
    exact ⟨fun v => (le i v).trans (h.1 _),fun v w hv hw =>
      (same i v w).mpr (h.2 _ _ (hv.trans (le i v)) (hw.trans (le i w)))⟩)
  refine ⟨fun v => if h : v ∈ T then c (e ⟨v,h⟩) else 0,?_⟩
  intro v hv w hw ne i eq
  dsimp only
  rw [dif_pos hv,dif_pos hw]
  exact good i _ _ (fun h => ne (congrArg Subtype.val (e.injective h)))
    ((same i _ _).mpr (by simpa [z] using eq))


/-- Resolving only the small tests suffices for this pair of matchings. -/
theorem lift_test (size : ∀ i a, Nat.card {v // L i v = a} = 4)
    (mn : Disjoint M N) (m : ∀ i, Set.InjOn (L i) M) (n : ∀ i, Set.InjOn (L i) N)
    (test : ∀ T ⊆ (M ∪ N)ᶜ, 5 ≤ T.card → T.card ≤ 9 * ((k-M.card)+(k-N.card)) →
      (∀ v ∈ T, 4 ≤ (T.filter (fun w => v ≠ w ∧ ∃ i, L i v = L i w)).card) →
      ∃ c : Fin (4*k) → Fin 4, ∀ v ∈ T, ∀ w ∈ T, v ≠ w → ∀ i, L i v = L i w → c v ≠ c w) :
    ∃ col : Fin (4*k) → Fin 6, ∀ i v w, v ≠ w → L i v = L i w → col v ≠ col w := by
  have localTest (T : Finset (Fin (4*k))) (ht : T ⊆ (M ∪ N)ᶜ) (ne : T.Nonempty)
      (deg : ∀ v ∈ T, 4 ≤ (T.filter (fun w => v ≠ w ∧ ∃ i, L i v = L i w)).card) :
      ∃ c : Fin (4*k) → Fin 4, ∀ v ∈ T, ∀ w ∈ T, v ≠ w → ∀ i, L i v = L i w → c v ≠ c w := by
    have dis : Disjoint T (M ∪ N) :=
      disjoint_left.mpr (fun _ hv => mem_compl.mp (ht hv))
    obtain ⟨tm,tn⟩ := disjoint_union_right.mp dis
    exact test T ht (lower_size ne deg) (kernel_size size mn tm tn m n deg) deg
  obtain ⟨c,proper⟩ := peel L (M ∪ N)ᶜ localTest
  exact combine mn m n c proper

theorem perfect_pair (size : ∀ i a, Nat.card {v // L i v = a} = 4)
    (mn : Disjoint M N) (m : ∀ i, Set.InjOn (L i) M) (n : ∀ i, Set.InjOn (L i) N)
    (hm : M.card = k) (hn : N.card = k) :
    ∃ col : Fin (4*k) → Fin 6, ∀ i v w, v ≠ w → L i v = L i w → col v ≠ col w := by
  apply lift_test size mn m n
  intro T _ lo hi _
  rw [hm,hn] at hi
  omega

end Apply

theorem main : H1 → H2 → type_of% @OMA.S_mo_143656.main := by
  intro check hard k L size inj
  by_cases near : ∃ M N : Finset (Fin (4*k)), Disjoint M N ∧
      (∀ i, Set.InjOn (L i) M) ∧ (∀ i, Set.InjOn (L i) N) ∧
      (k-M.card) + (k-N.card) ≤ 1
  · obtain ⟨M,N,mn,m,n,miss⟩ := near
    apply lift_test size mn m n
    intro T ht lo hi _
    have dis : Disjoint T (M ∪ N) :=
      disjoint_left.mpr (fun _ hv => mem_compl.mp (ht hv))
    obtain ⟨tm,tn⟩ := disjoint_union_right.mp dis
    exact compress check size inj mn tm tn m n miss lo (by omega)
  · obtain ⟨M,N,mn,m,n,test⟩ := hard k L size inj (by
      intro M N mn m n
      by_contra! h
      exact near ⟨M,N,mn,m,n,by omega⟩)
    exact lift_test size mn m n test

end OMA.R_mo_143656_R3
