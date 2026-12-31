import FormalConjectures.Wikipedia.BoundedBurnsideProblem
import Mathlib
-- Adapted from BurnsideART (https://github.com/ster-oc/BurnsideART), Apache-2.0.
-- Lean formalization by Elias Judin and Stefano Rocca, after Atkarskaya, Rips and Tent.
-- 此处更改了模块、引理接口、分秩归纳及相应的 Lean 4.33.1 证明。
theorem List.HasPeriod.artFactor {α:Type*} {u w:List α} {p:ℕ}
    (per:List.HasPeriod w p) (h:u <:+: w):List.HasPeriod u p := by
  obtain ⟨s,t,rfl⟩ := h
  exact per.factor
theorem FreeGroup.IsReduced.artFactor {α:Type*} {u w:List (α × Bool)}
    (hr:FreeGroup.IsReduced w) (h:u <:+: w):FreeGroup.IsReduced u := by
  obtain ⟨s,t,rfl⟩ := h
  exact hr.left_of_append.right_of_append
namespace ART
theorem bl639 {α:Type*} [DecidableEq α]
    (A B:List (α × Bool)) (hA:FreeGroup.IsReduced A) (hB:FreeGroup.IsReduced B) :
    ∃ P Q X:List (α × Bool),A = P ++ X ∧ B = FreeGroup.invRev X ++ Q ∧
      FreeGroup.IsReduced (P ++ Q) := by
  induction A using List.reverseRecOn generalizing B with
  | nil => exact ⟨[],B,[],rfl,by simp only [FreeGroup.invRev_empty,List.nil_append],hB⟩
  | append_singleton A a ih =>
    cases B with
    | nil =>
      exact ⟨A ++ [a],[],[],(List.append_nil _).symm,
        by simp only [FreeGroup.invRev_empty,List.nil_append],by simpa only [List.append_nil] using hA⟩
    | cons b B =>
      by_cases zmT:b = (a.1,!a.2)
      · subst b
        obtain ⟨P,Q,X,hAP,hBQ,hred⟩ := ih B hA.left_of_append hB.tail
        refine ⟨P,Q,X ++ [a],?_,?_,hred⟩
        · rw [hAP,List.append_assoc]
        · rw [hBQ,FreeGroup.invRev_append]
          rfl
      · refine ⟨A ++ [a],b :: B,[],(List.append_nil _).symm,
          by simp only [FreeGroup.invRev_empty,List.nil_append],?_⟩
        apply List.isChain_append.mpr
        refine ⟨hA,hB,?_⟩
        intro x hx y hy hab
        have hx':x = a := by simpa only [List.getLast?_concat,Option.mem_def,
          Option.some.injEq] using hx.symm
        have hy':y = b := by simpa only [List.head?_cons,Option.mem_def,
          Option.some.injEq] using hy.symm
        subst x
        subst y
        by_contra Zcq
        exact zmT (Prod.ext hab.symm (Bool.eq_not.mpr (Ne.symm Zcq)))
theorem bl171 {α:Type*} [DecidableEq α]
    (x:FreeGroup α) (hx:x ≠ 1):FreeGroup.reduceCyclically x.toWord ≠ [] := by
  intro qO
  have hd := congrArg FreeGroup.mk
    (FreeGroup.reduceCyclically.conj_conjugator_reduceCyclically x.toWord)
  apply hx
  simpa only [qO,List.nil_append,List.append_nil,← FreeGroup.mul_mk,
    ← FreeGroup.inv_mk,FreeGroup.mk_toWord,mul_inv_cancel] using hd.symm
theorem bl904 {α:Type*} [DecidableEq α]
    (x:FreeGroup α) (hx:x ≠ 1) (k:ℕ) (hk:2 ≤ k) :
    x.toWord.length < (x ^ k).toWord.length := by
  have hk0:k ≠ 0 := by omega
  have ZH:(x ^ k).toWord =
      FreeGroup.reduceCyclically.conjugator x.toWord ++
        (List.replicate k (FreeGroup.reduceCyclically x.toWord)).flatten ++
          FreeGroup.invRev (FreeGroup.reduceCyclically.conjugator x.toWord) := by
    rw [FreeGroup.toWord_pow,
      FreeGroup.reduceCyclically.reduce_flatten_replicate FreeGroup.isReduced_toWord k,
      if_neg hk0]
  have ZwK := congrArg List.length ZH
  have hlen := congrArg List.length
    (FreeGroup.reduceCyclically.conj_conjugator_reduceCyclically x.toWord)
  simp [FreeGroup.invRev] at ZwK hlen
  have hpos:0 < (FreeGroup.reduceCyclically x.toWord).length :=
    List.length_pos_iff.mpr (bl171 x hx)
  have hmul:(FreeGroup.reduceCyclically x.toWord).length <
      k * (FreeGroup.reduceCyclically x.toWord).length := by
    simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right (by omega:1 < k) hpos
  omega
theorem bl1769 {α:Type*} [DecidableEq α]
    (P L:List (α × Bool)) :
    FreeGroup.reduceCyclically (P ++ L ++ FreeGroup.invRev P) = FreeGroup.reduceCyclically L := by
  induction P with
  | nil => simp only [List.nil_append,FreeGroup.invRev_empty,List.append_nil]
  | cons a P ih =>
    have ZH:(a :: P) ++ L ++ FreeGroup.invRev (a :: P) =
        a :: (P ++ L ++ FreeGroup.invRev P) ++ [(a.1,!a.2)] := by
      rw [FreeGroup.invRev_cons]
      simp only [FreeGroup.invRev,List.map_cons,List.map_nil,List.reverse_cons,
        List.reverse_nil,List.cons_append,List.append_assoc,List.nil_append]
    rw [ZH,List.cons_append,FreeGroup.reduceCyclically.cons_append]
    simpa using ih
theorem bl170 {α:Type*} [DecidableEq α] (L:List (α × Bool)) :
    FreeGroup.reduceCyclically L <:+: L :=
  ⟨FreeGroup.reduceCyclically.conjugator L,FreeGroup.invRev
    (FreeGroup.reduceCyclically.conjugator L),
    FreeGroup.reduceCyclically.conj_conjugator_reduceCyclically L⟩
theorem bl157 {α:Type*}
    (c L:List (α × Bool))
    (h:FreeGroup.IsCyclicallyReduced (c ++ L ++ FreeGroup.invRev c)):c = [] := by
  cases c with
  | nil => rfl
  | cons a c =>
    rw [FreeGroup.invRev_cons] at h
    have hc:FreeGroup.IsCyclicallyReduced
        (a :: (c ++ L ++ FreeGroup.invRev c) ++ [(a.1,!a.2)]) := by
      simpa only [FreeGroup.invRev,List.map_cons,List.map_nil,List.reverse_cons,
        List.reverse_nil,List.cons_append,List.append_assoc,List.nil_append] using h
    have hf := (FreeGroup.isCyclicallyReduced_cons_append_iff.mp hc).2 rfl
    cases ha:a.2 <;> simp [ha] at hf
theorem bl189 {α:Type*} [DecidableEq α]
    (x:FreeGroup α) (k:ℕ) (hk:0 < k)
    (h:FreeGroup.IsCyclicallyReduced (x ^ k).toWord) :
    FreeGroup.IsCyclicallyReduced x.toWord := by
  rw [FreeGroup.toWord_pow,
    FreeGroup.reduceCyclically.reduce_flatten_replicate FreeGroup.isReduced_toWord k,
    if_neg (Nat.ne_of_gt hk)] at h
  have hc := bl157 _ _ h
  have hd := FreeGroup.reduceCyclically.conj_conjugator_reduceCyclically x.toWord
  simp only [hc,FreeGroup.invRev,List.reverse_nil,List.map_nil,
    List.nil_append,List.append_nil] at hd
  rw [← hd]
  exact FreeGroup.reduceCyclically.isCyclicallyReduced FreeGroup.isReduced_toWord
theorem bl1902 {α:Type*} [DecidableEq α]
    (x:FreeGroup α) (hx:FreeGroup.IsCyclicallyReduced x.toWord) (k:ℕ) :
    (x ^ k).toWord = (List.replicate k x.toWord).flatten := by
  rw [FreeGroup.toWord_pow,(hx.flatten_replicate k).isReduced.reduce_eq]
theorem bl757 {α:Type*} [DecidableEq α]
    (a:FreeGroup α) (ha:FreeGroup.IsCyclicallyReduced a.toWord) (k N:ℕ) :
    (List.replicate N (a ^ k).toWord).flatten =
      (List.replicate (k * N) a.toWord).flatten := by
  have hak:FreeGroup.IsCyclicallyReduced (a ^ k).toWord := by
    rw [bl1902 a ha k]
    exact ha.flatten_replicate k
  calc
    _ = ((a ^ k) ^ N).toWord := (bl1902 (a ^ k) hak N).symm
    _ = (a ^ (k * N)).toWord := by rw [pow_mul]
    _ = _ := bl1902 a ha (k * N)
theorem bl188 {α:Type*} [DecidableEq α]
    (a:FreeGroup α) (ha:FreeGroup.IsCyclicallyReduced a.toWord) :
    FreeGroup.IsCyclicallyReduced a⁻¹.toWord := by
  have ZH:(a⁻¹ ^ 2).toWord = a⁻¹.toWord ++ a⁻¹.toWord := by
    rw [inv_pow,FreeGroup.toWord_inv,bl1902 a ha 2]
    simp only [List.replicate_succ,List.replicate_zero,List.flatten_cons,
      List.flatten_nil,List.append_nil,FreeGroup.invRev_append,FreeGroup.toWord_inv]
  have hred:FreeGroup.IsReduced (a⁻¹.toWord ++ a⁻¹.toWord) := by
    rw [← ZH]
    exact FreeGroup.isReduced_toWord
  exact ⟨(List.isChain_append.mp hred).1,(List.isChain_append.mp hred).2.2⟩
theorem bl190 {α:Type*} (L W:List (α × Bool))
    (hW:FreeGroup.IsReduced W) (h:L ++ L <:+: W) :
    FreeGroup.IsCyclicallyReduced L := by
  have zbN := hW.artFactor h
  have zj9 := List.isChain_append.mp zbN
  exact ⟨zj9.1,zj9.2.2⟩
theorem bl187 {α:Type*} (A B:List (α × Bool))
    (h:FreeGroup.IsCyclicallyReduced (A ++ B)) :
    FreeGroup.IsCyclicallyReduced (B ++ A) := by
  have hred := (h.flatten_replicate 3).isReduced
  have zbN:(B ++ A) ++ (B ++ A) <:+: (List.replicate 3 (A ++ B)).flatten := by
    refine ⟨A,B,?_⟩
    simp only [List.replicate_succ,List.replicate_zero,List.flatten_cons,
      List.flatten_nil,List.append_nil,List.append_assoc]
  exact bl190 _ _ hred zbN
theorem bl191 {α:Type*} (L:List (α × Bool))
    (h:FreeGroup.IsCyclicallyReduced L) (i:ℕ) :
    FreeGroup.IsCyclicallyReduced (L.rotate i) := by
  rw [List.rotate_eq_drop_append_take_mod]
  apply bl187
  simpa only [List.take_append_drop] using h
theorem bl293 {α:Type*} [DecidableEq α] (A:FreeGroup α) :
    ∃ W Z b:FreeGroup α,
      (∀ M:ℕ,1 ≤ M → (A ^ M).toWord =
        W.toWord ++ (List.replicate M b.toWord).flatten ++ Z.toWord) ∧ IsConj A b := by
  let P := FreeGroup.reduceCyclically.conjugator A.toWord
  let C := FreeGroup.reduceCyclically A.toWord
  let W:FreeGroup α := FreeGroup.mk P
  let b:FreeGroup α := FreeGroup.mk C
  have Q8:P ++ C ++ FreeGroup.invRev P = A.toWord :=
    FreeGroup.reduceCyclically.conj_conjugator_reduceCyclically A.toWord
  have hP:FreeGroup.IsReduced P := FreeGroup.isReduced_toWord.artFactor
    ⟨[],C ++ FreeGroup.invRev P,by simpa only [List.nil_append,List.append_assoc] using Q8⟩
  have hC:FreeGroup.IsCyclicallyReduced C :=
    FreeGroup.reduceCyclically.isCyclicallyReduced FreeGroup.isReduced_toWord
  have zI3:W.toWord = P := by rw [FreeGroup.toWord_mk,hP.reduce_eq]
  have zpm:b.toWord = C := by rw [FreeGroup.toWord_mk,hC.isReduced.reduce_eq]
  have zhf:A = W * b * W⁻¹ := by
    simpa only [W,b,← FreeGroup.mul_mk,← FreeGroup.inv_mk,
      FreeGroup.mk_toWord,mul_assoc] using congrArg FreeGroup.mk Q8.symm
  refine ⟨W,W⁻¹,b,?_,?_⟩
  · intro M hM
    rw [FreeGroup.toWord_pow,
      FreeGroup.reduceCyclically.reduce_flatten_replicate FreeGroup.isReduced_toWord M,
      if_neg (by omega:M ≠ 0),zI3,zpm,FreeGroup.toWord_inv,zI3]
  · apply isConj_iff.mpr
    refine ⟨W⁻¹,?_⟩
    rw [zhf]
    simp only [inv_inv,inv_mul_cancel_left,mul_assoc,inv_mul_cancel,mul_one]
theorem bl1144 {G:Type*} [Group G] (g L b R:G)
    (hg:g = L * R) (ZwL:g ^ 2 = L * b * R) :
    ∀ N:ℕ,g ^ (N + 1) = L * b ^ N * R := by
  have v9:R * L = b := by
    apply mul_left_cancel (a := L)
    apply mul_right_cancel (b := R)
    calc
      L * (R * L) * R = (L * R) ^ 2 := by simp only [pow_two,mul_assoc]
      _ = g ^ 2 := by rw [hg]
      _ = L * b * R := ZwL
      _ = _ := by simp only [mul_assoc]
  intro N
  induction N with
  | zero => simpa only [Nat.zero_add,pow_one,pow_zero,mul_one] using hg
  | succ N ih =>
    rw [pow_succ,ih,hg,pow_succ]
    calc
      _ = L * b ^ N * (R * L) * R := by simp only [mul_assoc]
      _ = _ := by rw [v9]; simp only [mul_assoc]
theorem bl834 {G:Type*} [Group G] (A b W Z:G) (K M₀:ℕ)
    (v7:∀ M,M₀ ≤ M → A ^ M = W * b ^ (M - K) * Z):IsConj A b := by
  let M := max M₀ K
  have hM := v7 M (le_max_left _ _)
  have hM₁ := v7 (M + 1) ((le_max_left _ _).trans (Nat.le_succ M))
  have zcC:M + 1 - K = (M - K) + 1 := by
    have hKM:K ≤ M := le_max_right _ _
    omega
  have ZHK:A * (W * b ^ (M - K) * Z) =
      (W * b) * (b ^ (M - K) * Z) := by
    calc
      _ = A * A ^ M := by rw [hM]
      _ = A ^ (M + 1) := (pow_succ' A M).symm
      _ = W * b ^ (M + 1 - K) * Z := hM₁
      _ = _ := by rw [zcC,pow_succ']; simp only [mul_assoc]
  have hsem:A * W = W * b := by
    apply mul_right_cancel (b := b ^ (M - K) * Z)
    simpa only [mul_assoc] using ZHK
  apply IsConj.symm
  apply isConj_iff.mpr
  exact ⟨W,(mul_inv_eq_iff_eq_mul).mpr hsem.symm⟩
theorem bl843 (G:Type*) [Group G] [IsFreeGroup G]
    [IsMulCommutative G]:IsCyclic G := by
  classical
  let e := IsFreeGroup.mulEquiv G
  have hsub:Subsingleton (IsFreeGroup.Generators G) := by
    refine ⟨?_⟩
    intro i j
    have h:FreeGroup.of i * FreeGroup.of j = FreeGroup.of j * FreeGroup.of i := by
      apply e.injective
      simp only [map_mul]
      exact mul_comm' _ _
    have red (a b:IsFreeGroup.Generators G) :
        FreeGroup.IsReduced [(a,true),(b,true)] := by
      simp [FreeGroup.isReduced_cons_cons]
    have hw := congrArg FreeGroup.toWord h
    simp only [FreeGroup.toWord_mul,FreeGroup.toWord_of,List.cons_append,
      List.nil_append,(red _ _).reduce_eq] at hw
    exact congrArg Prod.fst (List.cons.inj hw).1
  have vG:IsCyclic (FreeGroup (IsFreeGroup.Generators G)) :=
    by
      cases isEmpty_or_nonempty (IsFreeGroup.Generators G) with
      | inl zcB => infer_instance
      | inr hne =>
        letI:Unique (IsFreeGroup.Generators G) := uniqueOfSubsingleton hne.some
        infer_instance
  exact e.isCyclic.mp vG
theorem bl255 {α:Type*} (x y:FreeGroup α) (hxy:Commute x y) :
    ∃ z:FreeGroup α,∃ u v:ℤ,x = z ^ u ∧ y = z ^ v := by
  classical
  let H := Subgroup.closure ({x,y}:Set (FreeGroup α))
  have zDY:({x,y}:Set (FreeGroup α)).Pairwise Commute := by
    intro a ha b hb _
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact Commute.refl _
    · exact hxy
    · exact hxy.symm
    · exact Commute.refl _
  let:IsMulCommutative H := Subgroup.isMulCommutative_closure (by
    intro a ha b hb
    by_cases h:a = b
    · rw [h]
    exact (zDY ha hb h).eq)
  let:IsCyclic H := bl843 H
  have hx:x ∈ H := Subgroup.subset_closure (by simp)
  have hy:y ∈ H := Subgroup.subset_closure (by simp)
  obtain ⟨z,hz⟩ := exists_zpow_surjective H
  obtain ⟨u,hu⟩ := hz ⟨x,hx⟩
  obtain ⟨v,hv⟩ := hz ⟨y,hy⟩
  refine ⟨z.val,u,v,?_,?_⟩
  · simpa only [Subgroup.coe_zpow] using (congrArg Subtype.val hu).symm
  · simpa only [Subgroup.coe_zpow] using (congrArg Subtype.val hv).symm
theorem bl60 {G:Type*} [Group G] [IsMulTorsionFree G]
    {x:G} (hx:x ≠ 1):Function.Injective (fun n:ℤ => x ^ n) := by
  intro a b h
  by_contra hne
  apply hx
  apply zpow_left_injective (sub_ne_zero.mpr hne)
  change x ^ (a - b) = (1:G) ^ (a - b)
  rw [zpow_sub,show x ^ a = x ^ b from h,mul_inv_cancel,one_zpow]
theorem bl145 {G:Type*} [Group G] [IsMulTorsionFree G]
    (x y:G) (n:ℕ) (hn:n ≠ 0) (h:Commute x (y ^ n)):Commute x y := by
  have hpow:(x * y * x⁻¹) ^ n = y ^ n := by
    rw [conj_pow,h.eq]
    simp only [mul_assoc,mul_inv_cancel,mul_one]
  exact mul_inv_eq_iff_eq_mul.mp (pow_left_injective hn hpow)
theorem bl202 {G:Type*} [Group G] [IsMulTorsionFree G]
    (a:G) (h:IsConj a a⁻¹):a = 1 := by
  obtain ⟨g,hg⟩ := isConj_iff.mp h
  have hga:g * a = a⁻¹ * g := mul_inv_eq_iff_eq_mul.mp hg
  have hAgA:a * g * a = g := by
    calc
      _ = a * (g * a) := mul_assoc _ _ _
      _ = a * (a⁻¹ * g) := by rw [hga]
      _ = g := mul_inv_cancel_left _ _
  have hpow:(g * a) ^ 2 = g ^ 2 := by
    rw [pow_two,pow_two]
    calc
      _ = g * (a * g * a) := by simp only [mul_assoc]
      _ = g * g := by rw [hAgA]
  have heq:g * a = g := pow_left_injective (by omega:(2:ℕ) ≠ 0) hpow
  apply mul_left_cancel (a := g)
  simpa only [mul_one] using heq
theorem bl956 {α:Type*} (L:List (α × Bool)) (i:ℕ) :
    IsConj (FreeGroup.mk L) (FreeGroup.mk (L.rotate i)) := by
  let P := FreeGroup.mk (L.take (i % L.length))
  let Q := FreeGroup.mk (L.drop (i % L.length))
  have hL:FreeGroup.mk L = P * Q := by
    rw [FreeGroup.mul_mk,List.take_append_drop]
  have hrot:FreeGroup.mk (L.rotate i) = Q * P := by
    rw [List.rotate_eq_drop_append_take_mod,FreeGroup.mul_mk]
  rw [hL,hrot]
  apply isConj_iff.mpr
  exact ⟨P⁻¹,by simp only [inv_inv,inv_mul_cancel_left]⟩
theorem bl941 {G:Type*} [Group G] (s:ℕ → Set G) (x:G) :
    x ∈ Subgroup.normalClosure (⋃ i,s i) ↔
      ∃ r,x ∈ Subgroup.normalClosure (⋃ i ≤ r,s i) := by
  have zTz {i j:ℕ} (hij:i ≤ j) :
      Subgroup.normalClosure (⋃ k ≤ i,s k) ≤
        Subgroup.normalClosure (⋃ k ≤ j,s k) := by
    apply Subgroup.normalClosure_mono
    intro y hy
    obtain ⟨k,hk⟩ := Set.mem_iUnion.mp hy
    obtain ⟨hki,hyk⟩ := Set.mem_iUnion.mp hk
    exact Set.mem_iUnion.mpr ⟨k,Set.mem_iUnion.mpr ⟨hki.trans hij,hyk⟩⟩
  constructor
  · intro hx
    induction hx using Subgroup.closure_induction with
    | mem y hy =>
      obtain ⟨a,ha,hay⟩ := Group.mem_conjugatesOfSet_iff.mp hy
      obtain ⟨r,hr⟩ := Set.mem_iUnion.mp ha
      refine ⟨r,?_⟩
      apply Group.conjugatesOfSet_subset Subgroup.subset_normalClosure
      exact Group.mem_conjugatesOfSet_iff.mpr
        ⟨a,Set.mem_iUnion.mpr ⟨r,Set.mem_iUnion.mpr ⟨le_rfl,hr⟩⟩,hay⟩
    | one => exact ⟨0,Subgroup.one_mem _⟩
    | mul a b ha hb iha ihb =>
      obtain ⟨i,hi⟩ := iha
      obtain ⟨j,hj⟩ := ihb
      exact ⟨max i j,Subgroup.mul_mem _ (zTz (le_max_left _ _) hi)
        (zTz (le_max_right _ _) hj)⟩
    | inv a ha iha =>
      obtain ⟨r,hr⟩ := iha
      exact ⟨r,Subgroup.inv_mem _ hr⟩
  · rintro ⟨r,hr⟩
    apply Subgroup.normalClosure_mono ?_ hr
    intro y hy
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hy
    obtain ⟨_,hyi⟩ := Set.mem_iUnion.mp hi
    exact Set.mem_iUnion.mpr ⟨i,hyi⟩
end ART
namespace StepManyWords
private def ManyWords:Prop := Set.Infinite {x:FreeGroup (Fin 2) |
  ∀ B:List (Fin 2 × Bool),B ≠ [] → ¬(List.replicate 3 B).flatten <:+: x.toWord}
private def Criterion:Prop :=
  ∃ (R:ℕ → Set (FreeGroup (Fin 2))) (c:ℕ → FreeGroup (Fin 2) → FreeGroup (Fin 2)),
    (∀ x,x ^ 557 ∈ Subgroup.normalClosure (⋃ i,R i)) ∧
    (∀ r x y,x / y ∈ Subgroup.normalClosure (⋃ i ≤ r,R i) → c r x = c r y) ∧
    (∀ r x,(∀ B:List (Fin 2 × Bool),B ≠ [] →
      ¬(List.replicate 3 B).flatten <:+: x.toWord) → c r x = x)
theorem combine:ManyWords → Criterion → type_of% @BoundedBurnsideProblem.bounded_burnside_problem := by
  intro h1 h2 hall
  obtain ⟨R,c,hp,Zis,hfix⟩ := h2
  let S := {x:FreeGroup (Fin 2) | ∀ B:List (Fin 2 × Bool),B ≠ [] →
    ¬(List.replicate 3 B).flatten <:+: x.toWord}
  let G := PresentedGroup (⋃ i,R i)
  let q:FreeGroup (Fin 2) →* G := PresentedGroup.mk _
  have hq:Function.Surjective q := PresentedGroup.mk_surjective _
  have zF (x:G):x ^ 557 = 1 := by
    obtain ⟨y,rfl⟩ := hq x
    rw [← map_pow]
    exact QuotientGroup.eq_one_iff _ |>.mpr (hp y)
  letI:Finite G := hall G (Group.fg_of_surjective hq) 557 (by decide) zF
  have hi:Function.Injective (fun x:S => q x.val) := by
    intro x y he
    have hm:x.val / y.val ∈ Subgroup.normalClosure (⋃ i,R i) :=
      QuotientGroup.eq_iff_div_mem.mp he
    obtain ⟨r,hr⟩ := (ART.bl941 R _).mp hm
    exact Subtype.ext ((hfix r _ x.property).symm.trans
      ((Zis r _ _ hr).trans (hfix r _ y.property)))
  exact h1.to_subtype.not_finite (Finite.of_injective _ hi)
end StepManyWords
namespace ART
theorem bl1140 {G:Type*} [Group G] (N:Subgroup G) [N.Normal]
    (a b:G) (n:ℕ)
    (hab:IsConj (QuotientGroup.mk' N a) (QuotientGroup.mk' N b))
    (hb:b ^ n ∈ N):a ^ n ∈ N := by
  have hbq:(QuotientGroup.mk' N b) ^ n = 1 := by
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr hb
  have Tk := IsConj.pow n hab
  rw [hbq] at Tk
  have haq := isConj_one_left.mp Tk
  rw [← map_pow] at haq
  exact (QuotientGroup.eq_one_iff _).mp haq
theorem bl756 {α:Type*} (L:List α) {i j:ℕ} (h:i ≤ j) :
    (List.replicate i L).flatten <+: (List.replicate j L).flatten := by
  refine ⟨(List.replicate (j - i) L).flatten,?_⟩
  rw [← List.flatten_append,← List.replicate_add,Nat.add_sub_of_le h]
theorem bl58 {α:Type*} (P Q:List α) (k:ℕ) :
    Q ++ (List.replicate k (P ++ Q)).flatten =
      (List.replicate k (Q ++ P)).flatten ++ Q := by
  induction k with
  | zero => simp only [List.replicate_zero,List.flatten_nil,List.append_nil,List.nil_append]
  | succ k ih =>
    simp only [List.replicate_succ,List.flatten_cons]
    calc
      _ = (Q ++ P) ++ (Q ++ (List.replicate k (P ++ Q)).flatten) := by
        simp only [List.append_assoc]
      _ = _ := by rw [ih]; simp only [List.append_assoc]
theorem bl268 {α:Type*} (a u:List α) (k:ℕ)
    (hu:u <:+: (List.replicate k a).flatten) :
    ∃ P Q:List α,a = P ++ Q ∧
      u <+: (List.replicate (k + 1) (Q ++ P)).flatten := by
  induction k with
  | zero =>
    have Zcw:u = [] := List.length_eq_zero_iff.mp (by
      have h := hu.length_le
      simpa only [List.replicate_zero,List.flatten_nil,List.length_nil,Nat.le_zero] using h)
    exact ⟨[],a,(List.nil_append a).symm,by rw [Zcw]; exact List.nil_prefix⟩
  | succ k ih =>
    rw [List.replicate_succ,List.flatten_cons] at hu
    rcases List.infix_append_iff.mp hu with ZQ | ZK | jw
    · obtain ⟨P,R,ha⟩ := ZQ
      refine ⟨P,u ++ R,by simpa only [List.append_assoc] using ha.symm,?_⟩
      have hp:u <+: (u ++ R) ++ P := ⟨R ++ P,by simp only [List.append_assoc]⟩
      have vN:(u ++ R) ++ P <+:
          (List.replicate (k + 1 + 1) ((u ++ R) ++ P)).flatten := by
        simpa only [List.replicate_succ,List.replicate_zero,List.flatten_cons,
          List.flatten_nil,List.append_nil] using
          bl756 ((u ++ R) ++ P) (show 1 ≤ k + 1 + 1 by omega)
      exact hp.trans vN
    · obtain ⟨P,Q,ha,hp⟩ := ih ZK
      exact ⟨P,Q,ha,hp.trans (bl756 _ (by omega))⟩
    · obtain ⟨u₁,u₂,ZH,hu₁,hu₂⟩ := jw
      obtain ⟨P,hP⟩ := hu₁
      refine ⟨P,u₁,hP.symm,?_⟩
      have hpre:u <+: u₁ ++ (List.replicate k a).flatten := by
        rw [ZH]
        exact (List.prefix_append_right_inj u₁).mpr hu₂
      rw [← hP,bl58] at hpre
      have Yf:(List.replicate k (u₁ ++ P)).flatten ++ u₁ <+:
          (List.replicate (k + 1) (u₁ ++ P)).flatten := by
        rw [List.replicate_succ',List.flatten_append,List.flatten_singleton]
        exact (List.prefix_append_right_inj _).mpr (List.prefix_append _ _)
      exact hpre.trans (Yf.trans (bl756 _ (by omega)))
theorem bl745 {α:Type*} [Finite α] [DecidableEq α] (L:ℕ) :
    Set.Finite {x:FreeGroup α | x.toWord.length ≤ L} := by
  apply ((List.finite_length_le (α × Bool) L).image FreeGroup.mk).subset
  intro x hx
  exact ⟨x.toWord,hx,FreeGroup.mk_toWord⟩
theorem bl722 {α:Type*} {s:Set α} (hs:s.Finite)
    (P:α → ℕ → Prop) (h:∀ x ∈ s,∃ r,P x r) :
    ∃ R,∀ x ∈ s,∃ r < R,P x r := by
  classical
  let:Finite s := hs.to_subtype
  choose k hk using fun x:s => h x.val x.property
  obtain ⟨N,hN⟩ := (Set.finite_range k).bddAbove
  refine ⟨N + 1,?_⟩
  intro x hx
  exact ⟨k ⟨x,hx⟩,Nat.lt_succ_of_le (hN (Set.mem_range_self _)),hk ⟨x,hx⟩⟩
end ART
namespace StepCover
private def Cover:Prop :=
  ∀ R C:ℕ → Set (FreeGroup (Fin 2)),(∀ a:FreeGroup (Fin 2),(∀ y:FreeGroup (Fin 2),∀ k:ℕ,2 ≤ k → y ^ k ≠ a) →
      (∀ i,∃ A ∈ C i,(List.replicate 15 a.toWord).flatten <:+: A.toWord) →
      (∀ j,a ^ 557 ∉ R j) → ∀ r,3 ≤ r →
      (∀ b:FreeGroup (Fin 2),(∀ y:FreeGroup (Fin 2),∀ k:ℕ,2 ≤ k → y ^ k ≠ b) →
        (∃ d,(List.replicate 15 b.toWord).flatten <:+: a.toWord.rotate d) →
        ∃ j < r,b ^ 557 ∈ R j) → a ^ 557 ∈ R r) →
    ∀ b:FreeGroup (Fin 2),b ≠ 1 → FreeGroup.IsCyclicallyReduced b.toWord →
      (∀ i,∃ A ∈ C i,(List.replicate 15 b.toWord).flatten <:+: A.toWord) →
      b ^ 557 ∈ Subgroup.normalClosure (⋃ i,R i)
private def Short:Prop :=
  ∀ x:FreeGroup (Fin 2),(∀ B:List (Fin 2 × Bool),B ≠ [] →
    ¬(List.replicate 3 B).flatten <:+: x.toWord) →
    ∀ a:FreeGroup (Fin 2),a ≠ 1 → ∀ k:ℕ,∀ u:List (Fin 2 × Bool),
      u <:+: (List.replicate k a.toWord).flatten → u <:+: x.toWord →
      u.length < 3 * a.toWord.length
private def Tower:Prop :=
  ∃ (R C:ℕ → Set (FreeGroup (Fin 2))) (c:ℕ → FreeGroup (Fin 2) → FreeGroup (Fin 2)),
    (∀ a:FreeGroup (Fin 2),(∀ y:FreeGroup (Fin 2),∀ k:ℕ,2 ≤ k → y ^ k ≠ a) →
      (∀ i,∃ A ∈ C i,(List.replicate 15 a.toWord).flatten <:+: A.toWord) →
      (∀ j,a ^ 557 ∉ R j) → ∀ r,3 ≤ r →
      (∀ b:FreeGroup (Fin 2),(∀ y:FreeGroup (Fin 2),∀ k:ℕ,2 ≤ k → y ^ k ≠ b) →
        (∃ d,(List.replicate 15 b.toWord).flatten <:+: a.toWord.rotate d) →
        ∃ j < r,b ^ 557 ∈ R j) → a ^ 557 ∈ R r) ∧
    (∀ x,x ^ 557 ∉ Subgroup.normalClosure (⋃ i,R i) →
      ∃ b:FreeGroup (Fin 2),b ≠ 1 ∧ FreeGroup.IsCyclicallyReduced b.toWord ∧
        (∀ i,∃ A ∈ C i,(List.replicate 15 b.toWord).flatten <:+: A.toWord) ∧
        IsConj (QuotientGroup.mk' (Subgroup.normalClosure (⋃ i,R i)) x)
          (QuotientGroup.mk' (Subgroup.normalClosure (⋃ i,R i)) b)) ∧
    (∀ r x y,x / y ∈ Subgroup.normalClosure (⋃ i ≤ r,R i) → c r x = c r y) ∧
    (∀ r x,x ∈ C r → c r x = x) ∧ C 0 = Set.univ ∧
    (∀ i x,x ∈ C i →
      (∀ a:FreeGroup (Fin 2),a ≠ 1 → a ^ 557 ∈ R (i+1) →
        ∀ k:ℕ,∀ u:List (Fin 2 × Bool),
          u <:+: (List.replicate k a.toWord).flatten → u <:+: x.toWord →
          u.length ≤ 201 * a.toWord.length) → x ∈ C (i+1))
theorem combine:Cover → Short → Tower → StepManyWords.Criterion := by
  intro cover short stages
  obtain ⟨R,C,c,rule,period,congr,fixed,zero,step⟩ := stages
  refine ⟨R,c,?_,congr,?_⟩
  · intro x
    by_contra hx
    obtain ⟨b,hb,hc,hocc,Tk⟩ := period x hx
    exact hx (ART.bl1140 _ x b 557 Tk
      (cover R C rule b hb hc hocc))
  · intro r x hx
    apply fixed
    induction r with
    | zero => rw [zero]; exact Set.mem_univ _
    | succ i ih =>
      apply step i x ih
      intro a ha _ k u hu hsub
      exact (short x hx a ha k u hu hsub).le.trans (Nat.mul_le_mul_right _ (by decide))
end StepCover
namespace ART
theorem bl879 {α:Type*} (a L₁ R₁ L₂ R₂:List (α × Bool))
    (ha:a ≠ [])
    (h₁:FreeGroup.IsReduced (L₁ ++ (List.replicate 15 a).flatten ++ R₁))
    (h₂:FreeGroup.IsReduced (L₂ ++ (List.replicate 15 a).flatten ++ R₂))
    (N:ℕ) (hN:15 ≤ N) :
    FreeGroup.IsReduced (L₁ ++ (List.replicate N a).flatten ++ R₂) := by
  have vN:(List.replicate 15 a).flatten = a ++ (List.replicate 14 a).flatten := by
    rw [show 15 = 14 + 1 by rfl,List.replicate_succ,List.flatten_cons]
  have Yf:(List.replicate 15 a).flatten = (List.replicate 14 a).flatten ++ a := by
    rw [show 15 = 14 + 1 by rfl,List.replicate_succ',List.flatten_append,List.flatten_singleton]
  have ZQ:FreeGroup.IsReduced (L₁ ++ a) := by
    apply h₁.artFactor
    refine ⟨[],(List.replicate 14 a).flatten ++ R₁,?_⟩
    rw [vN]
    simp only [List.nil_append,List.append_assoc]
  have ZK:FreeGroup.IsReduced (a ++ R₂) := by
    apply h₂.artFactor
    refine ⟨L₂ ++ (List.replicate 14 a).flatten,[],?_⟩
    rw [Yf]
    simp only [List.append_nil,List.append_assoc]
  have ZwM := FreeGroup.IsReduced.append_overlap ZQ ZK ha
  have Zb5:FreeGroup.IsReduced (List.replicate 15 a).flatten :=
    h₁.artFactor ⟨L₁,R₁,rfl⟩
  have zbN:a ++ a <:+: (List.replicate 15 a).flatten := by
    have hp:(List.replicate 2 a).flatten <+: (List.replicate 15 a).flatten :=
      bl756 a (show 2 ≤ 15 by omega)
    simpa only [List.replicate_succ,List.replicate_zero,List.flatten_cons,
      List.flatten_nil,List.append_nil] using hp.isInfix
  have hcyc := bl190 _ _ Zb5 zbN
  exact FreeGroup.IsReduced.append_flatten_replicate_append hcyc ZwM (by omega:N ≠ 0)
theorem bl942 {α:Type*} (S:Set (List α))
    (a P M D R U V:List α) (hM:M = U ++ a ++ V)
    (zm5:∀ L₁ R₁ L₂ R₂:List α,
      L₁ ++ a ++ R₁ ∈ S → L₂ ++ a ++ R₂ ∈ S → L₁ ++ a ++ R₂ ∈ S)
    (jD:P ++ M ++ R ∈ S) (zbN:P ++ M ++ D ++ M ++ R ∈ S) :
    ∀ N:ℕ,P ++ M ++ (List.replicate N (D ++ M)).flatten ++ R ∈ S := by
  intro N
  induction N with
  | zero => simpa only [List.replicate_zero,List.flatten_nil,List.append_nil] using jD
  | succ N ih =>
    have ZQ:(P ++ M ++ D ++ U) ++ a ++ (V ++ R) ∈ S := by
      simpa only [hM,List.append_assoc] using zbN
    have ZK:(P ++ U) ++ a ++
        (V ++ (List.replicate N (D ++ M)).flatten ++ R) ∈ S := by
      simpa only [hM,List.append_assoc] using ih
    have h := zm5 (P ++ M ++ D ++ U) (V ++ R) (P ++ U)
      (V ++ (List.replicate N (D ++ M)).flatten ++ R) ZQ ZK
    simpa only [hM,List.replicate_succ,List.flatten_cons,List.append_assoc] using h
theorem bl269 {α:Type*} (a u:List α) (k:ℕ)
    (hu:u <:+: (List.replicate k a).flatten) (hlen:a.length ≤ u.length) :
    ∃ P Q:List α,a = P ++ Q ∧ Q ++ P <+: u := by
  obtain ⟨P,Q,ha,hp⟩ := bl268 a u k hu
  have vN:Q ++ P <+: (List.replicate (k + 1) (Q ++ P)).flatten := by
    simpa only [List.replicate_succ,List.replicate_zero,List.flatten_cons,
      List.flatten_nil,List.append_nil] using
      bl756 (Q ++ P) (show 1 ≤ k + 1 by omega)
  refine ⟨P,Q,ha,List.prefix_of_prefix_length_le vN hp ?_⟩
  simpa only [ha,List.length_append,Nat.add_comm] using hlen
theorem bl1790 {α:Type*} (a:List α) (t k:ℕ)
    (u:List α) (hu:u <:+: (List.replicate k a).flatten)
    (hlen:(t + 1) * a.length ≤ u.length) :
    (List.replicate t a).flatten <:+: u := by
  by_cases ha:a = []
  · subst a
    simpa only [List.flatten_replicate_nil] using (List.nil_infix (l := u))
  by_cases ht:t = 0
  · subst t
    exact List.nil_infix
  have jv:0 < a.length := List.length_pos_iff.mpr ha
  have htwo:2 * a.length ≤ (t + 1) * a.length :=
    Nat.mul_le_mul_right a.length (by omega)
  induction k generalizing u with
  | zero =>
    have Vh := hu.length_le
    simp only [List.replicate_zero,List.flatten_nil,List.length_nil] at Vh
    omega
  | succ k ih =>
    rw [List.replicate_succ,List.flatten_cons] at hu
    rcases List.infix_append_iff.mp hu with ZQ | ZK | jw
    · have ZV := ZQ.length_le
      omega
    · exact ih u ZK hlen
    · obtain ⟨u₁,u₂,vI,h₁,h₂⟩ := jw
      have zt7 := congrArg List.length vI
      simp only [List.length_append] at zt7
      have q5 := h₁.length_le
      have ZCw:t * a.length ≤ u₂.length := by
        rw [Nat.add_mul,Nat.one_mul] at hlen
        omega
      have hmax:u₂.length ≤ k * a.length := by simpa using h₂.length_le
      have htk := Nat.le_of_mul_le_mul_right (ZCw.trans hmax) jv
      have hpre:(List.replicate t a).flatten <+: u₂ :=
        List.prefix_of_prefix_length_le (bl756 a htk) h₂
          (by simpa using ZCw)
      rw [vI]
      exact hpre.isInfix.trans List.infix_append_right
theorem bl1048 {α:Type*} (a X Y:List α) (p q:ℕ)
    (hX:¬(List.replicate p a).flatten <:+: X)
    (hY:¬(List.replicate q a).flatten <:+: Y) :
    ¬(List.replicate (p + q) a).flatten <:+: X ++ Y := by
  let u := (List.replicate (p + q) a).flatten
  have vI:(List.replicate p a).flatten ++ (List.replicate q a).flatten = u := by
    rw [← List.flatten_append,← List.replicate_add]
  have hpre:(List.replicate p a).flatten <+: u := ⟨_,vI⟩
  have hsuf:(List.replicate q a).flatten <:+ u := ⟨_,vI⟩
  intro ZH
  rcases List.infix_append_iff.mp ZH with ZQ | ZK | jw
  · exact hX (hpre.isInfix.trans ZQ)
  · exact hY (hsuf.isInfix.trans ZK)
  · obtain ⟨u₁,u₂,heq,h₁,h₂⟩ := jw
    have hpre₁:u₁ <+: u := ⟨u₂,heq.symm⟩
    have hsuf₂:u₂ <:+ u := ⟨u₁,heq.symm⟩
    by_cases hlen:(List.replicate p a).flatten.length ≤ u₁.length
    · exact hX ((List.prefix_of_prefix_length_le hpre hpre₁ hlen).isInfix.trans h₁.isInfix)
    · have zDQ := congrArg List.length heq
      have zt7 := congrArg List.length vI
      simp only [List.length_append] at zDQ zt7
      dsimp only [u] at zDQ zt7
      have XC:(List.replicate q a).flatten.length ≤ u₂.length := by omega
      exact hY ((List.suffix_of_suffix_length_le hsuf hsuf₂ XC).isInfix.trans h₂.isInfix)
end ART
namespace ART
theorem bl790 {α:Type*} (L:List α) (k:ℕ) :
    List.HasPeriod (List.replicate k L).flatten L.length := by
  cases k with
  | zero => exact List.hasPeriod_empty _
  | succ k =>
    change (List.replicate (k + 1) L).flatten <+:
      List.take L.length (List.replicate (k + 1) L).flatten ++
        (List.replicate (k + 1) L).flatten
    have Zcj:List.take L.length (List.replicate (k + 1) L).flatten = L := by
      rw [List.replicate_succ,List.flatten_cons,List.take_left]
    rw [Zcj]
    simpa only [List.replicate_succ,List.flatten_cons] using
      (bl756 L (show k + 1 ≤ k + 2 by omega))
theorem bl140 {α:Type*} (a b c:List α) (k l:ℕ)
    (ha:c <:+: (List.replicate k a).flatten)
    (hb:c <:+: (List.replicate l b).flatten)
    (hlen:a.length + b.length - Nat.gcd a.length b.length ≤ c.length) :
    List.HasPeriod c (Nat.gcd a.length b.length) := by
  have hpa := (bl790 a k).artFactor ha
  have hpb := (bl790 b l).artFactor hb
  exact hpa.gcd hpb hlen
theorem bl206 {α:Type*} {w:List α} {d k:ℕ}
    (hp:w.HasPeriod d) (hlen:w.length = k * d) :
    w = (List.replicate k (w.take d)).flatten := by
  induction k generalizing w with
  | zero =>
    have hw:w = [] := List.length_eq_zero_iff.mp (by simpa using hlen)
    simp only [hw,List.replicate_zero,List.flatten_nil]
  | succ k ih =>
    have ZCx:(w.drop d).HasPeriod d :=
      hp.artFactor ⟨w.take d,[],by simp⟩
    have z8n:(w.drop d).length = k * d := by
      simp only [List.length_drop,hlen,Nat.succ_mul]
      omega
    have XC := ih ZCx z8n
    cases k with
    | zero =>
      have hw:w.take d = w := (List.take_eq_self_iff w).mpr (by simpa using hlen.le)
      simp only [List.replicate_succ,List.replicate_zero,List.flatten_cons,
        List.flatten_nil,List.append_nil,hw]
    | succ k =>
      have hd:d ≤ w.length := by rw [hlen,Nat.succ_mul]; omega
      have ZCy:d ≤ (w.drop d).length := by
        rw [z8n,Nat.succ_mul]
        omega
      have ht:(w.drop d).take d = w.take d := by
        apply ((hp.drop_prefix d).take d).eq_of_length
        rw [List.length_take,List.length_take,Nat.min_eq_left ZCy,
          Nat.min_eq_left hd]
      calc
        w = w.take d ++ w.drop d := (List.take_append_drop _ _).symm
        _ = w.take d ++ (List.replicate (k + 1) ((w.drop d).take d)).flatten :=
          congrArg (fun t => w.take d ++ t) XC
        _ = (List.replicate (k + 2) (w.take d)).flatten := by
          simp only [ht,List.replicate_succ,List.flatten_cons]
theorem bl253 {α:Type*} [DecidableEq α]
    (x y:FreeGroup α) (zp0:FreeGroup.IsCyclicallyReduced x.toWord)
    (zxJ:FreeGroup.IsCyclicallyReduced y.toWord) (k:ℕ) (hk:0 < k)
    (c:List (α × Bool)) (hcx:c <+: (x ^ k).toWord)
    (hcy:c <+: (y ^ k).toWord)
    (hlen:x.toWord.length + y.toWord.length -
      Nat.gcd x.toWord.length y.toWord.length ≤ c.length) :
    ∃ z:FreeGroup α,∃ u v:ℕ,x = z ^ u ∧ y = z ^ v := by
  by_cases hx:x = 1
  · exact ⟨y,0,1,by simpa only [pow_zero] using hx,(pow_one y).symm⟩
  by_cases hy:y = 1
  · exact ⟨x,1,0,(pow_one x).symm,by simpa only [pow_zero] using hy⟩
  have zBZ:0 < x.toWord.length := List.length_pos_iff.mpr
    (fun h => hx (FreeGroup.toWord_eq_nil_iff.mp h))
  have zDP:0 < y.toWord.length := List.length_pos_iff.mpr
    (fun h => hy (FreeGroup.toWord_eq_nil_iff.mp h))
  let d := Nat.gcd x.toWord.length y.toWord.length
  have hdx:d ≤ x.toWord.length := Nat.gcd_le_left _ zBZ
  have hdy:d ≤ y.toWord.length := Nat.gcd_le_right _ zDP
  have hxl:x.toWord.length ≤ c.length := by change _ + _ - d ≤ _ at hlen; omega
  have hyl:y.toWord.length ≤ c.length := by change _ + _ - d ≤ _ at hlen; omega
  rw [bl1902 x zp0 k] at hcx
  rw [bl1902 y zxJ k] at hcy
  have Zit:x.toWord <+: (List.replicate k x.toWord).flatten := by
    simpa only [List.replicate_succ,List.replicate_zero,List.flatten_cons,
      List.flatten_nil,List.append_nil] using
      (bl756 x.toWord (show 1 ≤ k by omega))
  have Ziu:y.toWord <+: (List.replicate k y.toWord).flatten := by
    simpa only [List.replicate_succ,List.replicate_zero,List.flatten_cons,
      List.flatten_nil,List.append_nil] using
      (bl756 y.toWord (show 1 ≤ k by omega))
  have hxc:x.toWord <+: c := List.prefix_of_prefix_length_le Zit hcx hxl
  have hyc:y.toWord <+: c := List.prefix_of_prefix_length_le Ziu hcy hyl
  have hpc := bl140 x.toWord y.toWord c k k
    hcx.isInfix hcy.isInfix hlen
  have hpx:x.toWord.HasPeriod d := hpc.artFactor hxc.isInfix
  have hpy:y.toWord.HasPeriod d := hpc.artFactor hyc.isInfix
  obtain ⟨u,hu⟩ := Nat.gcd_dvd_left x.toWord.length y.toWord.length
  obtain ⟨v,hv⟩ := Nat.gcd_dvd_right x.toWord.length y.toWord.length
  have ZCz:x.toWord.take d = c.take d := by
    apply (hxc.take d).eq_of_length
    rw [List.length_take,List.length_take,Nat.min_eq_left hdx,
      Nat.min_eq_left (hdx.trans hxl)]
  have ZCA:y.toWord.take d = c.take d := by
    apply (hyc.take d).eq_of_length
    rw [List.length_take,List.length_take,Nat.min_eq_left hdy,
      Nat.min_eq_left (hdy.trans hyl)]
  have ZqH := bl206 hpx
    (show x.toWord.length = u * d by simpa only [Nat.mul_comm] using hu)
  have ZqI := bl206 hpy
    (show y.toWord.length = v * d by simpa only [Nat.mul_comm] using hv)
  rw [ZCz] at ZqH
  rw [ZCA] at ZqI
  have ZHL:x = FreeGroup.mk (c.take d) ^ u := by
    rw [FreeGroup.pow_mk,← ZqH,FreeGroup.mk_toWord]
  have ZHM:y = FreeGroup.mk (c.take d) ^ v := by
    rw [FreeGroup.pow_mk,← ZqI,FreeGroup.mk_toWord]
  exact ⟨FreeGroup.mk (c.take d),u,v,ZHL,ZHM⟩
theorem bl144 {α:Type*} [DecidableEq α]
    (x y:FreeGroup α) (zp0:FreeGroup.IsCyclicallyReduced x.toWord)
    (zxJ:FreeGroup.IsCyclicallyReduced y.toWord) (k:ℕ) (hk:0 < k)
    (c:List (α × Bool)) (hcx:c <+: (x ^ k).toWord)
    (hcy:c <+: (y ^ k).toWord)
    (hlen:x.toWord.length + y.toWord.length -
      Nat.gcd x.toWord.length y.toWord.length ≤ c.length):Commute x y := by
  obtain ⟨z,u,v,hx,hy⟩ := bl253
    x y zp0 zxJ k hk c hcx hcy hlen
  rw [hx,hy]
  exact Commute.pow_pow_self _ _ _
end ART
namespace ART
theorem bl1050 {α:Type*}
    (a E W₁ D W₂ P Q:List α)
    (hE:¬(List.replicate 15 a).flatten <:+: E)
    (hW₁:¬(List.replicate 45 a).flatten <:+: W₁)
    (hD:¬(List.replicate 15 a).flatten <:+: D)
    (hW₂:¬(List.replicate 45 a).flatten <:+: W₂)
    (vI:P ++ Q = E ++ W₁ ++ D ++ W₂) :
    ¬(List.replicate 165 a).flatten <:+: Q ++ P := by
  have hsub {t:ℕ} {U V:List α} (hV:¬(List.replicate t a).flatten <:+: V)
      (hUV:U <:+: V):¬(List.replicate t a).flatten <:+: U :=
    fun h => hV (h.trans hUV)
  have ZoM (U V X Y Z:List α) (p q s t u:ℕ)
      (hU:¬(List.replicate p a).flatten <:+: U)
      (hV:¬(List.replicate q a).flatten <:+: V)
      (hX:¬(List.replicate s a).flatten <:+: X)
      (hY:¬(List.replicate t a).flatten <:+: Y)
      (hZ:¬(List.replicate u a).flatten <:+: Z)
      (hlen:p + q + s + t + u ≤ 165) :
      ¬(List.replicate 165 a).flatten <:+: U ++ V ++ X ++ Y ++ Z := by
    have hno := bl1048 a (U ++ V ++ X ++ Y) Z (p + q + s + t) u
      (bl1048 a (U ++ V ++ X) Y (p + q + s) t
        (bl1048 a (U ++ V) X (p + q) s
          (bl1048 a U V p q hU hV) hX) hY) hZ
    exact fun h => hno ((bl756 a hlen).isInfix.trans h)
  have hsplit₁:E ++ (W₁ ++ (D ++ W₂)) = P ++ Q := by
    simpa only [List.append_assoc] using vI.symm
  rcases List.append_eq_append_iff.mp hsplit₁ with
    ⟨J₁,hP,htail₁⟩ | ⟨J,zls,hQ⟩
  · rcases List.append_eq_append_iff.mp htail₁ with
      ⟨J₂,hJ₁,htail₂⟩ | ⟨J,hW₁word,hQ⟩
    · rcases List.append_eq_append_iff.mp htail₂ with
        ⟨J₃,hJ₂,hW₂word⟩ | ⟨J,Xy,hQ⟩
      · have hJ₃:J₃ <+: W₂ := ⟨Q,hW₂word.symm⟩
        have ZdA:Q <:+ W₂ := ⟨J₃,hW₂word.symm⟩
        rw [hP,hJ₁,hJ₂]
        have zF := ZoM Q E W₁ D J₃ 45 15 45 15 45
          (hsub hW₂ ZdA.isInfix) hE hW₁ hD (hsub hW₂ hJ₃.isInfix) (by omega)
        simpa only [List.append_assoc] using zF
      · have hJ₂sub:J₂ <+: D := ⟨J,Xy.symm⟩
        have Ziv:J <:+ D := ⟨J₂,Xy.symm⟩
        rw [hP,hJ₁,hQ]
        have zF := ZoM J W₂ E W₁ J₂ 15 45 15 45 15
          (hsub hD Ziv.isInfix) hW₂ hE hW₁ (hsub hD hJ₂sub.isInfix) (by omega)
        simpa only [List.append_assoc] using zF
    · have hJ₁sub:J₁ <+: W₁ := ⟨J,hW₁word.symm⟩
      have Ziv:J <:+ W₁ := ⟨J₁,hW₁word.symm⟩
      rw [hP,hQ]
      have zF := ZoM J D W₂ E J₁ 45 15 45 15 45
        (hsub hW₁ Ziv.isInfix) hD hW₂ hE (hsub hW₁ hJ₁sub.isInfix) (by omega)
      simpa only [List.append_assoc] using zF
  · have Zdz:P <+: E := ⟨J,zls.symm⟩
    have Ziv:J <:+ E := ⟨P,zls.symm⟩
    rw [hQ]
    have zF := ZoM J W₁ D W₂ P 15 45 15 45 15
      (hsub hE Ziv.isInfix) hW₁ hD hW₂ (hsub hE Zdz.isInfix) (by omega)
    simpa only [List.append_assoc] using zF
theorem bl1847 {α:Type*} (u P W R p q D₁ D₂:List α)
    (ZQ:p ++ D₁ = P ++ W) (ZK:D₂ ++ q = W ++ R)
    (hD₁:¬u <:+: D₁) (hD₂:¬u <:+: D₂) (JH:u <:+: W) :
    ∃ U V:List α,p = P ++ U ∧ q = V ++ R ∧ U <+: W ∧ V <:+ W := by
  have zye:∃ U,p = P ++ U ∧ W = U ++ D₁ := by
    rcases List.append_eq_append_iff.mp ZQ with ⟨U,hP,hD⟩ | ⟨U,hp,hW⟩
    · exact False.elim (hD₁ (JH.trans (show W <:+: D₁ from ⟨U,[],by simpa using hD.symm⟩)))
    · exact ⟨U,hp,hW⟩
  have zIQ:∃ V,W = D₂ ++ V ∧ q = V ++ R := by
    rcases List.append_eq_append_iff.mp ZK with ⟨V,hW,hq⟩ | ⟨V,hD,hR⟩
    · exact ⟨V,hW,hq⟩
    · exact False.elim (hD₂ (JH.trans (show W <:+: D₂ from ⟨[],V,by simpa using hD.symm⟩)))
  obtain ⟨U,hp,hWU⟩ := zye
  obtain ⟨V,hWV,hq⟩ := zIQ
  exact ⟨U,V,hp,hq,⟨D₁,hWU.symm⟩,⟨D₂,hWV.symm⟩⟩
theorem bl1198 {α:Type*}
    (a P W R p q D₁ D₂:List α)
    (ZQ:p ++ D₁ = P ++ W) (ZK:D₂ ++ q = W ++ R)
    (hD₁:¬(List.replicate 15 a).flatten <:+: D₁)
    (hD₂:¬(List.replicate 15 a).flatten <:+: D₂)
    (JH:(List.replicate 45 a).flatten <:+: W) :
    ∃ M:List α,W = D₂ ++ M ++ D₁ ∧ p = P ++ D₂ ++ M ∧
      q = M ++ D₁ ++ R ∧ (List.replicate 15 a).flatten <:+: M := by
  have z8o:(List.replicate 15 a).flatten <:+: W :=
    (bl756 a (show 15 ≤ 45 by omega)).isInfix.trans JH
  have zye:∃ S,p = P ++ S ∧ W = S ++ D₁ := by
    rcases List.append_eq_append_iff.mp ZQ with ⟨S,hP,hD⟩ | ⟨S,hp,hW⟩
    · exact False.elim (hD₁ (z8o.trans (show W <:+: D₁ from ⟨S,[],by simpa using hD.symm⟩)))
    · exact ⟨S,hp,hW⟩
  have zIQ:∃ T,W = D₂ ++ T ∧ q = T ++ R := by
    rcases List.append_eq_append_iff.mp ZK with ⟨T,hW,hq⟩ | ⟨T,hD,hR⟩
    · exact ⟨T,hW,hq⟩
    · exact False.elim (hD₂ (z8o.trans (show W <:+: D₂ from ⟨[],T,by simpa using hD.symm⟩)))
  obtain ⟨S,hp,z0P⟩ := zye
  obtain ⟨T,zIR,hq⟩ := zIQ
  have zjD:D₂ ++ T = S ++ D₁ := zIR.symm.trans z0P
  rcases List.append_eq_append_iff.mp zjD with
    ⟨M,hS,hT⟩ | ⟨J,hD₂word,hD₁word⟩
  · have hW:W = D₂ ++ M ++ D₁ := by rw [z0P,hS]
    refine ⟨M,hW,?_,?_,?_⟩
    · rw [hp,hS]; simp only [List.append_assoc]
    · rw [hq,hT]
    · by_contra hM
      have hno := bl1048 a (D₂ ++ M) D₁ (15 + 15) 15
        (bl1048 a D₂ M 15 15 hD₂ hM) hD₁
      exact hno (by rw [← hW]; exact JH)
  · have hT:¬(List.replicate 15 a).flatten <:+: T := by
      intro h
      apply hD₁
      exact h.trans (show T <:+: D₁ from ⟨J,[],by simpa using hD₁word.symm⟩)
    have hno := bl1048 a D₂ T 15 15 hD₂ hT
    apply False.elim
    apply hno
    rw [← zIR]
    exact (bl756 a (show 15 + 15 ≤ 45 by omega)).isInfix.trans JH
theorem bl184 {α:Type*} [DecidableEq α]
    (a P W p q D₁ D₂ D₃:List (α × Bool)) (t:ℕ)
    (ZQ:p ++ D₁ = P ++ W) (ZK:D₂ ++ q = W ++ FreeGroup.invRev P)
    (hW:¬(List.replicate t a).flatten <:+: W)
    (hD₁:¬(List.replicate t a).flatten <:+: FreeGroup.invRev D₁)
    (hD₂:¬(List.replicate t a).flatten <:+: FreeGroup.invRev D₂)
    (hD₃:¬(List.replicate t a).flatten <:+: D₃) :
    ¬(List.replicate (3 * t) a).flatten <:+: FreeGroup.reduceCyclically (p ++ D₃ ++ q) := by
  rw [show 3 * t = t + t + t by omega]
  have hsub {U V:List (α × Bool)} (hV:¬(List.replicate t a).flatten <:+: V)
      (hUV:U <:+: V):¬(List.replicate t a).flatten <:+: U :=
    fun h => hV (h.trans hUV)
  have zqJ (U V Z:List (α × Bool))
      (hU:¬(List.replicate t a).flatten <:+: U)
      (hV:¬(List.replicate t a).flatten <:+: V)
      (hZ:¬(List.replicate t a).flatten <:+: Z) :
      ¬(List.replicate (t + t + t) a).flatten <:+: FreeGroup.reduceCyclically (U ++ V ++ Z) := by
    intro h
    exact bl1048 a (U ++ V) Z (t + t) t
      (bl1048 a U V t t hU hV) hZ
      (h.trans (bl170 _))
  have htwo (U V:List (α × Bool))
      (hU:¬(List.replicate t a).flatten <:+: U)
      (hV:¬(List.replicate t a).flatten <:+: V) :
      ¬(List.replicate (t + t + t) a).flatten <:+: FreeGroup.reduceCyclically (U ++ V) := by
    intro h
    have Z4 := bl756 a (show t + t ≤ t + t + t by omega)
    exact bl1048 a U V t t hU hV
      ((Z4.isInfix.trans h).trans (bl170 _))
  rcases List.append_eq_append_iff.mp ZQ with ⟨S,hP,hD₁word⟩ | ⟨S,hp,z0P⟩
  · rcases List.append_eq_append_iff.mp ZK with ⟨T,zIR,hq⟩ | ⟨T,hD₂word,zTU⟩
    · have hT:T <:+: W := (show T <:+ W from ⟨D₂,zIR.symm⟩).isInfix
      have ZHN:FreeGroup.invRev S <:+: FreeGroup.invRev D₁ := by
        rw [hD₁word,FreeGroup.invRev_append]
        exact List.infix_append_right
      have hnew:p ++ D₃ ++ q = p ++ (D₃ ++ T ++ FreeGroup.invRev S) ++ FreeGroup.invRev p := by
        rw [hq,hP,FreeGroup.invRev_append]
        simp only [List.append_assoc]
      rw [hnew,bl1769]
      exact zqJ _ _ _ hD₃ (hsub hW hT) (hsub hD₁ ZHN)
    · have ZHO:P = FreeGroup.invRev q ++ FreeGroup.invRev T := by
        simpa only [FreeGroup.invRev_invRev,FreeGroup.invRev_append] using
          congrArg FreeGroup.invRev zTU
      have zjD:p ++ S = FreeGroup.invRev q ++ FreeGroup.invRev T :=
        hP.symm.trans ZHO
      rcases List.append_eq_append_iff.mp zjD with
        ⟨J,ZHP,hS⟩ | ⟨J,hp,ZHQ⟩
      · have hq:q = FreeGroup.invRev J ++ FreeGroup.invRev p := by
          simpa only [FreeGroup.invRev_invRev,FreeGroup.invRev_append] using
            congrArg FreeGroup.invRev ZHP
        have hJ:J <+: D₁ := by
          rw [hD₁word,hS]
          exact ⟨FreeGroup.invRev T ++ W,by simp only [List.append_assoc]⟩
        have hnew:p ++ D₃ ++ q = p ++ (D₃ ++ FreeGroup.invRev J) ++ FreeGroup.invRev p := by
          rw [hq]
          simp only [List.append_assoc]
        rw [hnew,bl1769]
        have ZvQ:FreeGroup.invRev J <:+ FreeGroup.invRev D₁ := by
          obtain ⟨R,hR⟩ := hJ
          exact ⟨FreeGroup.invRev R,by rw [← hR,FreeGroup.invRev_append]⟩
        exact htwo _ _ hD₃ (hsub hD₁ ZvQ.isInfix)
      · have hJ:J <+: FreeGroup.invRev D₂ := by
          rw [hD₂word,FreeGroup.invRev_append,ZHQ]
          exact ⟨S ++ FreeGroup.invRev W,by simp only [List.append_assoc]⟩
        have hnew:p ++ D₃ ++ q = FreeGroup.invRev q ++ (J ++ D₃) ++
            FreeGroup.invRev (FreeGroup.invRev q) := by
          rw [hp,FreeGroup.invRev_invRev]
          simp only [List.append_assoc]
        rw [hnew,bl1769]
        exact htwo _ _ (hsub hD₂ hJ.isInfix) hD₃
  · rcases List.append_eq_append_iff.mp ZK with ⟨T,zIR,hq⟩ | ⟨T,hD₂word,zTU⟩
    · have hS:S <:+: W := (show S <+: W from ⟨D₁,z0P.symm⟩).isInfix
      have hT:T <:+: W := (show T <:+ W from ⟨D₂,zIR.symm⟩).isInfix
      have hnew:p ++ D₃ ++ q = P ++ (S ++ D₃ ++ T) ++ FreeGroup.invRev P := by
        rw [hp,hq]
        simp only [List.append_assoc]
      rw [hnew,bl1769]
      exact zqJ _ _ _ (hsub hW hS) hD₃ (hsub hW hT)
    · have hP:P = FreeGroup.invRev q ++ FreeGroup.invRev T := by
        simpa only [FreeGroup.invRev_invRev,FreeGroup.invRev_append] using
          congrArg FreeGroup.invRev zTU
      have ZHR:FreeGroup.invRev T <:+: FreeGroup.invRev D₂ := by
        rw [hD₂word,FreeGroup.invRev_append]
        exact List.infix_append_left
      have hS:S <:+: W := (show S <+: W from ⟨D₁,z0P.symm⟩).isInfix
      have hnew:p ++ D₃ ++ q = FreeGroup.invRev q ++ (FreeGroup.invRev T ++ S ++ D₃) ++
          FreeGroup.invRev (FreeGroup.invRev q) := by
        rw [hp,hP,FreeGroup.invRev_invRev]
        simp only [List.append_assoc]
      rw [hnew,bl1769]
      exact zqJ _ _ _ (hsub hD₂ ZHR) (hsub hW hS) hD₃
theorem bl303 {α:Type*} (u X Y:List α) (hu:u <:+: X ++ Y) :
    ∃ A B:List α,u = A ++ B ∧ A <:+: X ∧ B <:+: Y := by
  rcases List.infix_append_iff.mp hu with hX | hY | jw
  · exact ⟨u,[],(List.append_nil u).symm,hX,List.nil_infix⟩
  · exact ⟨[],u,(List.nil_append u).symm,List.nil_infix,hY⟩
  · obtain ⟨A,B,ZH,hA,hB⟩ := jw
    exact ⟨A,B,ZH,hA.isInfix,hB.isInfix⟩
theorem bl304 {α:Type*} (u X Y Z:List α) (hu:u <:+: X ++ Y ++ Z) :
    ∃ A B C:List α,u = A ++ B ++ C ∧ A <:+: X ∧ B <:+: Y ∧ C <:+: Z := by
  obtain ⟨U,C,ZH,hU,hC⟩ := bl303 u (X ++ Y) Z hu
  obtain ⟨A,B,hAB,hA,hB⟩ := bl303 U X Y hU
  exact ⟨A,B,C,by rw [ZH,hAB],hA,hB,hC⟩
end ART
namespace ART
private def IsPrimitive {m:ℕ}:FreeGroup (Fin m) → Prop := fun x =>
    ∀ y:FreeGroup (Fin m),∀ k:ℕ,2 ≤ k → y ^ k ≠ x
theorem bl865 {m:ℕ} (x:FreeGroup (Fin m)) :
    IsPrimitive x ↔ ∀ y:FreeGroup (Fin m),∀ k:ℕ,2 ≤ k → y ^ k ≠ x := by
  rfl
theorem IsPrimitive.ne_one {m:ℕ} {x:FreeGroup (Fin m)} (hx:IsPrimitive x):x ≠ 1 := by
  have h := (bl865 x).mp hx 1 2 (Nat.le_refl 2)
  simpa only [one_pow,ne_eq,eq_comm] using h
theorem IsPrimitive.exponent_eq_one {m:ℕ} {x z:FreeGroup (Fin m)}
    (hx:IsPrimitive x) {k:ℕ} (hpow:z ^ k = x):k = 1 := by
  have hk0:k ≠ 0 := by
    intro hk
    apply hx.ne_one
    simpa only [hk,pow_zero] using hpow.symm
  by_contra hk1
  exact (bl865 x).mp hx z k (by omega) hpow
theorem IsPrimitive.zpow_exponent_eq_one_or_neg_one {m:ℕ} {x z:FreeGroup (Fin m)}
    (hx:IsPrimitive x) {k:ℤ} (hpow:z ^ k = x):k = 1 ∨ k = -1 := by
  cases k with
  | ofNat k =>
    rw [Int.ofNat_eq_natCast,zpow_natCast] at hpow
    have hk := hx.exponent_eq_one hpow
    subst k
    exact Or.inl rfl
  | negSucc k =>
    rw [zpow_negSucc,← inv_pow] at hpow
    have hk := hx.exponent_eq_one hpow
    have hk0:k = 0 := by omega
    subst k
    exact Or.inr rfl
theorem IsPrimitive.inv {m:ℕ} {x:FreeGroup (Fin m)} (hx:IsPrimitive x) :
    IsPrimitive x⁻¹ := by
  apply (bl865 x⁻¹).mpr
  intro y k hk hpow
  apply (bl865 x).mp hx y⁻¹ k hk
  simpa only [inv_pow,inv_inv] using congrArg Inv.inv hpow
theorem IsPrimitive.isConj {m:ℕ} {x y:FreeGroup (Fin m)}
    (hx:IsPrimitive x) (hxy:IsConj x y):IsPrimitive y := by
  obtain ⟨g,hg⟩ := isConj_iff.mp hxy
  apply (bl865 y).mpr
  intro z k hk hz
  apply (bl865 x).mp hx (g⁻¹ * z * g) k hk
  have hpow:(g⁻¹ * z * g) ^ k = g⁻¹ * z ^ k * g := by
    simpa only [inv_inv] using (conj_pow (a := g⁻¹) (b := z) (i := k))
  rw [hpow,hz,← hg]
  simp only [mul_assoc,inv_mul_cancel_left,inv_mul_cancel,mul_one]
theorem IsPrimitive.rotate {m:ℕ} {x:FreeGroup (Fin m)} (hx:IsPrimitive x) (i:ℕ) :
    IsPrimitive (FreeGroup.mk (x.toWord.rotate i)) := by
  apply hx.isConj
  simpa only [FreeGroup.mk_toWord] using bl956 x.toWord i
theorem bl143 {m:ℕ} (x y:FreeGroup (Fin m))
    (hy:IsPrimitive y):Commute x y ↔ x ∈ Subgroup.zpowers y := by
  constructor
  · intro hxy
    obtain ⟨z,u,v,z8p,zsc⟩ := bl255 x y hxy
    cases v with
    | ofNat k =>
      rw [Int.ofNat_eq_natCast,zpow_natCast] at zsc
      have hk := hy.exponent_eq_one zsc.symm
      rw [hk,pow_one] at zsc
      exact Subgroup.mem_zpowers_iff.mpr ⟨u,by rw [zsc]; exact z8p.symm⟩
    | negSucc k =>
      rw [zpow_negSucc,← inv_pow] at zsc
      have hk := hy.exponent_eq_one zsc.symm
      have hk0:k = 0 := by omega
      subst k
      rw [hk,pow_one] at zsc
      refine Subgroup.mem_zpowers_iff.mpr ⟨-u,?_⟩
      rw [zsc]
      simpa only [zpow_neg,inv_zpow,inv_inv] using z8p.symm
  · intro hx
    obtain ⟨u,hu⟩ := Subgroup.mem_zpowers_iff.mp hx
    rw [← hu]
    exact Commute.zpow_self y u
theorem IsPrimitive.eq_of_pow_eq_pow {m:ℕ} {x y:FreeGroup (Fin m)}
    (hx:IsPrimitive x) (hy:IsPrimitive y) {p q:ℕ} (hp:0 < p) (hq:0 < q)
    (hpow:x ^ p = y ^ q):x = y := by
  have ZCB:Commute y (x ^ p) := by rw [hpow]; exact Commute.self_pow y q
  have zxC := (bl145 y x p (by omega) ZCB).symm
  obtain ⟨u,hu⟩ := Subgroup.mem_zpowers_iff.mp
    ((bl143 x y hy).mp zxC)
  rcases hx.zpow_exponent_eq_one_or_neg_one hu with hu1 | hum1
  · rw [hu1,zpow_one] at hu
    exact hu.symm
  · rw [hum1,zpow_neg_one] at hu
    rw [← hu] at hpow
    have z6A:-(p:ℤ) = (q:ℤ) := bl60 hy.ne_one (by
      simpa only [zpow_neg,zpow_natCast,inv_pow] using hpow)
    omega
theorem bl203 {m:ℕ} (x y:FreeGroup (Fin m))
    (zp0:FreeGroup.IsCyclicallyReduced x.toWord)
    (zxJ:FreeGroup.IsCyclicallyReduced y.toWord) (hy:IsPrimitive y)
    (k:ℕ) (hk:0 < k) (c:List (Fin m × Bool))
    (hcx:c <+: (x ^ k).toWord) (hcy:c <+: (y ^ k).toWord)
    (hlen:x.toWord.length + y.toWord.length -
      Nat.gcd x.toWord.length y.toWord.length ≤ c.length) :
    ∃ u:ℕ,x = y ^ u := by
  obtain ⟨z,u,v,z8p,zsc⟩ := bl253
    x y zp0 zxJ k hk c hcx hcy hlen
  have hv0:v ≠ 0 := by
    intro hv
    apply hy.ne_one
    simpa only [hv,pow_zero] using zsc
  have hv1:v = 1 := by
    by_contra hv
    exact (bl865 y).mp hy z v (by omega) zsc.symm
  rw [hv1,pow_one] at zsc
  exact ⟨u,by rw [zsc]; exact z8p⟩
theorem bl142 {m:ℕ}
    (x y:FreeGroup (Fin m)) (hx:IsPrimitive x) (hy:IsPrimitive y)
    (zp0:FreeGroup.IsCyclicallyReduced x.toWord)
    (zxJ:FreeGroup.IsCyclicallyReduced y.toWord) (hxy:x ≠ y)
    (n:ℕ) (hn:0 < n) (c:List (Fin m × Bool))
    (hcx:c <+: (x ^ n).toWord) (hcy:c <+: (y ^ n).toWord) :
    c.length < x.toWord.length + y.toWord.length - Nat.gcd x.toWord.length y.toWord.length := by
  by_contra hlen
  obtain ⟨u,vF⟩ := bl203 x y zp0 zxJ hy n hn c hcx hcy
    (le_of_not_gt hlen)
  have hu:u = 1 := hx.exponent_eq_one vF.symm
  exact hxy (by simpa only [hu,pow_one] using vF)
theorem bl1846 {m:ℕ}
    (x y:FreeGroup (Fin m)) (hx:IsPrimitive x) (hy:IsPrimitive y)
    (zp0:FreeGroup.IsCyclicallyReduced x.toWord)
    (zxJ:FreeGroup.IsCyclicallyReduced y.toWord) (hxy:x ≠ y)
    (z8q:x.toWord.length ≤ y.toWord.length)
    (hno:¬(List.replicate 15 x.toWord).flatten <:+: y.toWord)
    (n:ℕ) (hn:15 ≤ n) (c:List (Fin m × Bool))
    (hcx:c <+: (x ^ n).toWord) (hcy:c <+: (y ^ n).toWord) :
    c.length < min (16 * x.toWord.length) (2 * y.toWord.length) := by
  have Yr := bl142 x y hx hy zp0 zxJ hxy
    n (by omega) c hcx hcy
  have hsum:c.length < x.toWord.length + y.toWord.length :=
    Yr.trans_le (Nat.sub_le _ _)
  have htwo:c.length < 2 * y.toWord.length := by omega
  have ZoN:c.length < 16 * x.toWord.length := by
    by_contra hlen
    have zpD:15 * x.toWord.length ≤ y.toWord.length := by omega
    have Ziw:15 * x.toWord.length ≤ c.length := by omega
    have Zit:(List.replicate 15 x.toWord).flatten <+: (x ^ n).toWord := by
      rw [bl1902 x zp0 n]
      exact bl756 _ hn
    have hxc:(List.replicate 15 x.toWord).flatten <+: c :=
      List.prefix_of_prefix_length_le Zit hcx (by
        simpa only [List.length_flatten,List.map_replicate,List.sum_replicate,
          nsmul_eq_mul,Nat.cast_id] using Ziw)
    have Ziu:y.toWord <+: (y ^ n).toWord := by
      rw [bl1902 y zxJ n]
      have vN:(List.replicate 1 y.toWord).flatten = y.toWord := by
        simp only [List.replicate_succ,List.replicate_zero,List.flatten_cons,
          List.flatten_nil,List.append_nil]
      have hp := bl756 y.toWord (show 1 ≤ n by omega)
      rw [vN] at hp
      exact hp
    apply hno
    exact (List.prefix_of_prefix_length_le (hxc.trans hcy) Ziu (by
      simpa only [List.length_flatten,List.map_replicate,List.sum_replicate,
        nsmul_eq_mul,Nat.cast_id] using zpD)).isInfix
  exact lt_min ZoN htwo
theorem bl836 {m:ℕ} (b c:FreeGroup (Fin m))
    (zad:FreeGroup.IsCyclicallyReduced b.toWord)
    (zt8:FreeGroup.IsCyclicallyReduced c.toWord) (hc:IsPrimitive c)
    (ziH:∀ P Q:List (Fin m × Bool),b.toWord = P ++ Q →
      ¬(List.replicate 165 c.toWord).flatten <:+: Q ++ P)
    (N:ℕ) (zqO:(List.replicate 166 c.toWord).flatten <:+:
      (List.replicate N b.toWord).flatten) :
    ∃ s:ℕ,IsConj b (c ^ s) := by
  obtain ⟨P,Q,hcut,Z4⟩ := bl268
    b.toWord (List.replicate 166 c.toWord).flatten N zqO
  have zmU:FreeGroup.IsCyclicallyReduced (Q ++ P) :=
    bl187 P Q (by rw [← hcut]; exact zad)
  let x:FreeGroup (Fin m) := FreeGroup.mk (Q ++ P)
  have zir:x.toWord = Q ++ P := by
    rw [FreeGroup.toWord_mk,zmU.isReduced.reduce_eq]
  have zp0:FreeGroup.IsCyclicallyReduced x.toWord := by rw [zir]; exact zmU
  have zIP:Q ++ P <+: (List.replicate (N + 1) (Q ++ P)).flatten := by
    simpa only [List.replicate_succ,List.replicate_zero,List.flatten_cons,
      List.flatten_nil,List.append_nil] using
      bl756 (Q ++ P) (show 1 ≤ N + 1 by omega)
  have q5:(Q ++ P).length < 165 * c.toWord.length := by
    by_contra hlen
    apply ziH P Q hcut
    have hpre := (bl756 c.toWord (show 165 ≤ 166 by omega)).trans Z4
    have zbL:(List.replicate 165 c.toWord).flatten.length ≤ (Q ++ P).length := by
      simpa only [List.length_flatten,List.map_replicate,List.sum_replicate,
        nsmul_eq_mul,Nat.cast_id] using le_of_not_gt hlen
    exact (List.prefix_of_prefix_length_le hpre zIP zbL).isInfix
  let k := max (N + 1) 166
  have hcx:(List.replicate 166 c.toWord).flatten <+: (x ^ k).toWord := by
    rw [bl1902 x zp0 k,zir]
    exact Z4.trans (bl756 _ (le_max_left _ _))
  have hcy:(List.replicate 166 c.toWord).flatten <+: (c ^ k).toWord := by
    rw [bl1902 c zt8 k]
    exact bl756 _ (le_max_right _ _)
  have hlen:x.toWord.length + c.toWord.length - Nat.gcd x.toWord.length c.toWord.length ≤
      (List.replicate 166 c.toWord).flatten.length := by
    rw [zir]
    simp only [List.length_flatten,List.map_replicate,List.sum_replicate,
      nsmul_eq_mul,Nat.cast_id]
    omega
  obtain ⟨s,hxs⟩ := bl203 x c zp0 zt8 hc k
    (by dsimp only [k]; omega) _ hcx hcy hlen
  refine ⟨s,?_⟩
  have yT:b.toWord.rotate P.length = Q ++ P := by
    rw [hcut,List.rotate_append_length_eq]
  have Tk:IsConj b x := by
    simpa only [yT,FreeGroup.mk_toWord] using bl956 b.toWord P.length
  rw [← hxs]
  exact Tk
theorem bl835 {m:ℕ} (b c:FreeGroup (Fin m))
    (zad:FreeGroup.IsCyclicallyReduced b.toWord)
    (zt8:FreeGroup.IsCyclicallyReduced c.toWord) (hc:IsPrimitive c)
    (E W₁ D W₂:List (Fin m × Bool)) (ZH:b.toWord = E ++ W₁ ++ D ++ W₂)
    (hE:¬(List.replicate 15 c.toWord).flatten <:+: E)
    (hW₁:¬(List.replicate 45 c.toWord).flatten <:+: W₁)
    (hD:¬(List.replicate 15 c.toWord).flatten <:+: D)
    (hW₂:¬(List.replicate 45 c.toWord).flatten <:+: W₂)
    (N:ℕ) (zqO:(List.replicate 166 c.toWord).flatten <:+:
      (List.replicate N b.toWord).flatten):∃ s:ℕ,IsConj b (c ^ s) := by
  apply bl836 b c zad zt8 hc ?_ N zqO
  intro P Q hcut
  exact bl1050 c.toWord E W₁ D W₂ P Q
    hE hW₁ hD hW₂ (hcut.symm.trans ZH)
theorem bl431 {m:ℕ} (x:FreeGroup (Fin m)) (hx:x ≠ 1) :
    ∃ a:FreeGroup (Fin m),∃ k:ℕ,IsPrimitive a ∧ 0 < k ∧ x = a ^ k := by
  classical
  suffices h:∀ L,∀ x:FreeGroup (Fin m),x.toWord.length = L → x ≠ 1 →
      ∃ a:FreeGroup (Fin m),∃ k:ℕ,IsPrimitive a ∧ 0 < k ∧ x = a ^ k by
    exact h _ x rfl hx
  intro L
  induction L using Nat.strong_induction_on with
  | h L ih =>
    intro x hlen hx
    by_cases zXf:IsPrimitive x
    · exact ⟨x,1,zXf,Nat.zero_lt_one,(pow_one x).symm⟩
    · have hnot:¬∀ y:FreeGroup (Fin m),∀ k:ℕ,2 ≤ k → y ^ k ≠ x :=
        fun ZwN => zXf ((bl865 x).mpr ZwN)
      simp only [not_forall,not_not] at hnot
      obtain ⟨y,k,hk,hpow⟩ := hnot
      have hy:y ≠ 1 := by
        intro hy
        apply hx
        rw [← hpow,hy,one_pow]
      have q5:y.toWord.length < L := by
        rw [← hlen,← hpow]
        exact bl904 y hy k hk
      obtain ⟨a,l,ha,hl,zsc⟩ := ih y.toWord.length q5 y rfl hy
      refine ⟨a,l * k,ha,Nat.mul_pos hl (by omega),?_⟩
      calc
        x = y ^ k := hpow.symm
        _ = (a ^ l) ^ k := by rw [zsc]
        _ = a ^ (l * k) := (pow_mul a l k).symm
theorem bl866 {m:ℕ} (a:FreeGroup (Fin m))
    (hlen:a.toWord.length = 1):IsPrimitive a := by
  apply (bl865 a).mpr
  intro y k hk hpow
  have hy:y ≠ 1 := by
    intro hy
    have ha:a = 1 := by rw [← hpow,hy,one_pow]
    rw [ha,FreeGroup.toWord_one,List.length_nil] at hlen
    omega
  have q5 := bl904 y hy k hk
  rw [hpow,hlen] at q5
  have zA5:y.toWord.length = 0 := by omega
  exact hy (FreeGroup.toWord_eq_nil_iff.mp (List.length_eq_zero_iff.mp zA5))
end ART
namespace ART.StageRaw
open scoped symmDiff
private class Input (n r:ℕ) where
  canonical:(m:ℕ) → Set (FreeGroup (Fin m))
  normal:(m:ℕ) → FreeGroup (Fin m) → FreeGroup (Fin m)
  relators:(m:ℕ) → Set (FreeGroup (Fin m))
  oldRelators:(m:ℕ) → Set (FreeGroup (Fin m))
  sequence:ℕ → Bool
private abbrev free {m:ℕ} (n:ℕ) (R:Set (FreeGroup (Fin m))) (exponent:ℕ)
    (x:FreeGroup (Fin m)):Prop :=
  ∀ a:FreeGroup (Fin m),IsPrimitive a → a ^ n ∉ R →
    ¬(List.replicate exponent a.toWord).flatten <:+: x.toWord
private abbrev triangle {m:ℕ} (n:ℕ) (R:Set (FreeGroup (Fin m)))
    (d₁ d₂ d₃:FreeGroup (Fin m)):Prop :=
  free n R 15 d₁ ∧ free n R 15 d₂ ∧ free n R 15 d₃ ∧
    d₁ * d₂ * d₃⁻¹ ∈ Subgroup.normalClosure R
private abbrev maximal (m n r:ℕ) (ctx:Input n r) (A:FreeGroup (Fin m))
    (L u R:List (Fin m × Bool)):Prop :=
  0 < r ∧ A.toWord = L ++ u ++ R ∧
    (∃ a:FreeGroup (Fin m),∃ K:ℕ,a ^ n ∈ ctx.relators m ∧
      u <+: (List.replicate K a.toWord).flatten) ∧
    ∀ L' u' R':List (Fin m × Bool),A.toWord = L' ++ u' ++ R' →
      (∃ b:FreeGroup (Fin m),∃ K:ℕ,b ^ n ∈ ctx.relators m ∧
        u' <+: (List.replicate K b.toWord).flatten) →
      L'.length ≤ L.length → L.length + u.length ≤ L'.length + u'.length → u'.length ≤ u.length
private abbrev turn (m n r:ℕ) (ctx:Input n r) (A B:FreeGroup (Fin m)):Prop :=
  A ∈ ctx.canonical m ∧
    ∃ L u R:List (Fin m × Bool),∃ a:FreeGroup (Fin m),∃ K:ℕ,
      maximal m n r ctx A L u R ∧ a ^ n ∈ ctx.relators m ∧
      u <+: (List.replicate K a.toWord).flatten ∧
      B = ctx.normal m (FreeGroup.mk L * (a ^ n)⁻¹ * FreeGroup.mk u * FreeGroup.mk R)
private abbrev isolated (m n r:ℕ) (ctx:Input n r) (A:FreeGroup (Fin m))
    (x y:List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)):Prop :=
  maximal m n r ctx A x.1 x.2.1 x.2.2 ∧ maximal m n r ctx A y.1 y.2.1 y.2.2 ∧
    ∃ M:List (Fin m × Bool),∃ d:FreeGroup (Fin m),d ^ n ∈ ctx.relators m ∧
      y.1 = x.1 ++ x.2.1 ++ M ∧ x.2.2 = M ++ y.2.1 ++ y.2.2 ∧
      (List.replicate 15 d.toWord).flatten <:+: M
end ART.StageRaw
namespace ART
open StageRaw
open scoped symmDiff
private structure Ar60 {ι:Type*} [LinearOrder ι]
    (m n r:ℕ) [ctx:Input n r] (E:ι → ι → Prop) [DecidableRel E] (S:Finset ι)
    (zH:ι → ℕ) (ZJ:ι → List (Fin m × Bool)) (z8:ι → FreeGroup (Fin m))
    (A:FreeGroup (Fin m))
    (occ:ι → List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (roots:ι → FreeGroup (Fin m)) (v5 QS:ι → List (Fin m × Bool)):Prop where
  pf_canonical:A ∈ ctx.canonical m
  pf_symmetric:∀ i j,E i j → E j i
  pf_irrefl:∀ i,¬E i i
  pf_adjacent:∀ i ∈ S,∀ j ∈ S,E i j → ∀ k ∈ S,i < k → k < j → False
  pf_degree_bound:∀ j ∈ S,(S.filter (E j)).card ≤ 2
  pf_maximal:∀ j ∈ S,maximal m n r ctx A (occ j).1 (occ j).2.1 (occ j).2.2
  pf_relator:∀ j ∈ S,roots j ^ n ∈ ctx.relators m
  pf_fractional:∀ j ∈ S,∃ K:ℕ,(occ j).2.1 <+: (List.replicate K (roots j).toWord).flatten
  pf_period_length:∀ j ∈ S,(roots j).toWord.length = zH j
  pf_ordered:∀ i ∈ S,∀ j ∈ S,i < j → (occ i).1.length < (occ j).1.length
  pf_separated:∀ i ∈ S,∀ j ∈ S,i < j → ¬E i j → isolated m n r ctx A (occ i) (occ j)
  pf_lower:∀ j ∈ S,(16 + 31 * (S.filter (E j)).card) * zH j ≤ (occ j).2.1.length
  pf_upper:∀ j ∈ S,(occ j).2.1.length ≤ (n - (61 + 31 * (S.filter (E j)).card)) * zH j
  pf_core_relator:∀ j ∈ S,z8 j ^ n ∈ ctx.relators m
  pf_core_period_length:∀ j ∈ S,(z8 j).toWord.length = zH j
  pf_core_fractional:∀ j ∈ S,∃ K:ℕ,ZJ j <+: (List.replicate K (z8 j).toWord).flatten
  pf_core_long:∀ j ∈ S,16 * zH j ≤ (ZJ j).length
  pf_core_decomposition:∀ j ∈ S,(occ j).2.1 = v5 j ++ ZJ j ++ QS j
  pf_reserve_left:∀ i ∈ S,∀ j ∈ S,E i j → i < j → 31 * zH j ≤ (v5 j).length
  pf_reserve_right:∀ i ∈ S,∀ j ∈ S,E i j → j < i → 31 * zH j ≤ (QS j).length
  pf_inactive:∀ j,j ∉ S → occ j = ([],[],[]) ∧ roots j = 1 ∧ v5 j = [] ∧ QS j = []
theorem Ar60.canonical:type_of% @Ar60.pf_canonical := @Ar60.pf_canonical
theorem Ar60.symmetric:type_of% @Ar60.pf_symmetric := @Ar60.pf_symmetric
theorem Ar60.irrefl:type_of% @Ar60.pf_irrefl := @Ar60.pf_irrefl
theorem Ar60.adjacent:type_of% @Ar60.pf_adjacent := @Ar60.pf_adjacent
theorem Ar60.degree_bound:type_of% @Ar60.pf_degree_bound := @Ar60.pf_degree_bound
theorem Ar60.maximal:type_of% @Ar60.pf_maximal := @Ar60.pf_maximal
theorem Ar60.relator:type_of% @Ar60.pf_relator := @Ar60.pf_relator
theorem Ar60.fractional:type_of% @Ar60.pf_fractional := @Ar60.pf_fractional
theorem Ar60.period_length:type_of% @Ar60.pf_period_length := @Ar60.pf_period_length
theorem Ar60.ordered:type_of% @Ar60.pf_ordered := @Ar60.pf_ordered
theorem Ar60.separated:type_of% @Ar60.pf_separated := @Ar60.pf_separated
theorem Ar60.lower:type_of% @Ar60.pf_lower := @Ar60.pf_lower
theorem Ar60.upper:type_of% @Ar60.pf_upper := @Ar60.pf_upper
theorem Ar60.core_relator:type_of% @Ar60.pf_core_relator := @Ar60.pf_core_relator
theorem Ar60.core_period_length:type_of% @Ar60.pf_core_period_length := @Ar60.pf_core_period_length
theorem Ar60.core_fractional:type_of% @Ar60.pf_core_fractional := @Ar60.pf_core_fractional
theorem Ar60.core_long:type_of% @Ar60.pf_core_long := @Ar60.pf_core_long
theorem Ar60.core_decomposition:type_of% @Ar60.pf_core_decomposition := @Ar60.pf_core_decomposition
theorem Ar60.reserve_left:type_of% @Ar60.pf_reserve_left := @Ar60.pf_reserve_left
theorem Ar60.reserve_right:type_of% @Ar60.pf_reserve_right := @Ar60.pf_reserve_right
theorem Ar60.inactive:type_of% @Ar60.pf_inactive := @Ar60.pf_inactive
theorem Ar60.build:type_of% @Ar60.mk := @Ar60.mk
private structure Ar61 {ι:Type*} [LinearOrder ι]
    (m n r:ℕ) [ctx:Input n r] (zH:ι → ℕ) (zX:Finset ι → FreeGroup (Fin m))
    (zA:Finset ι → ι → List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (zE:Finset ι → ι → FreeGroup (Fin m))
    (T:Finset ι) (i:ι)
    (occ:List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (root:FreeGroup (Fin m)):Prop where
  pf_canonical:zX T ∈ ctx.canonical m
  pf_maximal:maximal m n r ctx (zX T) occ.1 occ.2.1 occ.2.2
  pf_relator:root ^ n ∈ ctx.relators m
  pf_fractional:∃ K:ℕ,occ.2.1 <+: (List.replicate K root.toWord).flatten
  pf_period_length:root.toWord.length = zH i
  pf_lower:16 * zH i ≤ occ.2.1.length
  pf_output:zX (if i ∈ T then T.erase i else insert i T) = ctx.normal m
    (FreeGroup.mk occ.1 * (root ^ n)⁻¹ * FreeGroup.mk occ.2.1 * FreeGroup.mk occ.2.2)
  pf_unprocessed:i ∉ T → occ = zA T i ∧ root = zE T i
  pf_processed:i ∈ T →
    (n - 30) * zH i < (zA (T.erase i) i).2.1.length + occ.2.1.length ∧
    (zA (T.erase i) i).2.1.length + occ.2.1.length < (n + 30) * zH i
theorem Ar61.canonical:type_of% @Ar61.pf_canonical := @Ar61.pf_canonical
theorem Ar61.maximal:type_of% @Ar61.pf_maximal := @Ar61.pf_maximal
theorem Ar61.relator:type_of% @Ar61.pf_relator := @Ar61.pf_relator
theorem Ar61.fractional:type_of% @Ar61.pf_fractional := @Ar61.pf_fractional
theorem Ar61.period_length:type_of% @Ar61.pf_period_length := @Ar61.pf_period_length
theorem Ar61.lower:type_of% @Ar61.pf_lower := @Ar61.pf_lower
theorem Ar61.output:type_of% @Ar61.pf_output := @Ar61.pf_output
theorem Ar61.unprocessed:type_of% @Ar61.pf_unprocessed := @Ar61.pf_unprocessed
theorem Ar61.processed:type_of% @Ar61.pf_processed := @Ar61.pf_processed
theorem Ar61.build:type_of% @Ar61.mk := @Ar61.mk
private structure Ar63 {ι:Type*} [LinearOrder ι]
    (m n r:ℕ) [ctx:Input n r] (E:ι → ι → Prop) (i j:ι) (d:ℕ) (B:FreeGroup (Fin m))
    (zsp:List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (zbg:FreeGroup (Fin m)) (core zaV tO:List (Fin m × Bool))
    (zsu:List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (zhr:FreeGroup (Fin m)) (VK zaD:List (Fin m × Bool)):Prop where
  pf_maximal:maximal m n r ctx B zsu.1 zsu.2.1 zsu.2.2
  pf_relator:zhr ^ n ∈ ctx.relators m
  pf_fractional:∃ K:ℕ,zsu.2.1 <+: (List.replicate K zhr.toWord).flatten
  pf_period_length:zhr.toWord.length = d
  pf_core_decomposition:zsu.2.1 = VK ++ core ++ zaD
  pf_before_context:j < i → zsu.1 = zsp.1 ∧ VK = zaV
  pf_after_context:i < j → zsu.2.2 = zsp.2.2 ∧ zaD = tO
  pf_noninteracting:¬E i j → zsu.2.1 = zsp.2.1 ∧ zhr = zbg ∧ VK = zaV ∧ zaD = tO
  pf_length_lower_change:zsp.2.1.length < zsu.2.1.length + 31 * d
  pf_length_upper_change:zsu.2.1.length < zsp.2.1.length + 31 * d
theorem Ar63.maximal:type_of% @Ar63.pf_maximal := @Ar63.pf_maximal
theorem Ar63.relator:type_of% @Ar63.pf_relator := @Ar63.pf_relator
theorem Ar63.fractional:type_of% @Ar63.pf_fractional := @Ar63.pf_fractional
theorem Ar63.period_length:type_of% @Ar63.pf_period_length := @Ar63.pf_period_length
theorem Ar63.core_decomposition:type_of% @Ar63.pf_core_decomposition := @Ar63.pf_core_decomposition
theorem Ar63.before_context:type_of% @Ar63.pf_before_context := @Ar63.pf_before_context
theorem Ar63.after_context:type_of% @Ar63.pf_after_context := @Ar63.pf_after_context
theorem Ar63.noninteracting:type_of% @Ar63.pf_noninteracting := @Ar63.pf_noninteracting
theorem Ar63.length_lower_change:type_of% @Ar63.pf_length_lower_change := @Ar63.pf_length_lower_change
theorem Ar63.length_upper_change:type_of% @Ar63.pf_length_upper_change := @Ar63.pf_length_upper_change
theorem Ar63.build:type_of% @Ar63.mk := @Ar63.mk
private structure Ar36 (m n r:ℕ) [ctx:Input n r]
    (L V:List (Fin m × Bool)) (B p d₁ d₂ d₃ e root:FreeGroup (Fin m))
    (middle tail:List (Fin m × Bool))
    (observer:List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (d:ℕ):Prop where
  pf_triangle:triangle n (ctx.oldRelators m) d₁ d₂ d₃
  pf_free_right:free n (ctx.oldRelators m) 15 e
  pf_left:L = p.toWord ++ d₁.toWord
  pf_raw:V = d₂.toWord ++ middle ++ e.toWord
  pf_word:B.toWord = p.toWord ++ d₃.toWord ++ middle ++ tail
  pf_maximal:maximal m n r ctx B observer.1 observer.2.1 observer.2.2
  pf_relator:root ^ n ∈ ctx.relators m
  pf_fractional:∃ K:ℕ,observer.2.1 <+: (List.replicate K root.toWord).flatten
  pf_period_length:root.toWord.length = d
  pf_contains_start:observer.1.length ≤ p.toWord.length + d₃.toWord.length
  pf_contains_end:p.toWord.length + d₃.toWord.length + middle.length ≤
    observer.1.length + observer.2.1.length
theorem Ar36.triangle:type_of% @Ar36.pf_triangle := @Ar36.pf_triangle
theorem Ar36.free_right:type_of% @Ar36.pf_free_right := @Ar36.pf_free_right
theorem Ar36.left:type_of% @Ar36.pf_left := @Ar36.pf_left
theorem Ar36.raw:type_of% @Ar36.pf_raw := @Ar36.pf_raw
theorem Ar36.word:type_of% @Ar36.pf_word := @Ar36.pf_word
theorem Ar36.maximal:type_of% @Ar36.pf_maximal := @Ar36.pf_maximal
theorem Ar36.relator:type_of% @Ar36.pf_relator := @Ar36.pf_relator
theorem Ar36.fractional:type_of% @Ar36.pf_fractional := @Ar36.pf_fractional
theorem Ar36.period_length:type_of% @Ar36.pf_period_length := @Ar36.pf_period_length
theorem Ar36.contains_start:type_of% @Ar36.pf_contains_start := @Ar36.pf_contains_start
theorem Ar36.contains_end:type_of% @Ar36.pf_contains_end := @Ar36.pf_contains_end
theorem Ar36.build:type_of% @Ar36.mk := @Ar36.mk
private structure Ar31 (m n r N:ℕ) [ctx:Input n r] (A:FreeGroup (Fin m))
    (E:Fin N → Fin N → Prop) [DecidableRel E] (zH:Fin N → ℕ)
    (ZJ:Fin N → List (Fin m × Bool)) (z8:Fin N → FreeGroup (Fin m))
    (zX:Finset (Fin N) → FreeGroup (Fin m))
    (zA:Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (zE:Finset (Fin N) → Fin N → FreeGroup (Fin m))
    (z4 zS:Finset (Fin N) → Fin N → List (Fin m × Bool))
    (Zv:Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (Ze:Finset (Fin N) → Fin N → FreeGroup (Fin m)):Prop where
  pf_source:zX ∅ = A
  pf_graph:∀ i j,E i j ↔ i ⋖ j ∨ j ⋖ i
  pf_ordered:StrictMono (fun i => (zA ∅ i).1.length)
  pf_complete:Set.range (zA ∅) = {t | maximal m n r ctx A t.1 t.2.1 t.2.2 ∧
    ∃ a:FreeGroup (Fin m),a ^ n ∈ ctx.relators m ∧ ∃ K:ℕ,
      t.2.1 <+: (List.replicate K a.toWord).flatten ∧ 78 * a.toWord.length ≤ t.2.1.length}
  pf_original_bounds:∀ i,
    78 * zH i ≤ (zA ∅ i).2.1.length ∧
      (zA ∅ i).2.1.length ≤ (n - 123) * zH i
  pf_stage:∀ T,Ar60 m n r E (Finset.univ \ T) zH ZJ z8
    (zX T) (zA T) (zE T) (z4 T) (zS T)
  pf_face:∀ T,∀ i ∈ Finset.univ \ T,turn m n r ctx (zX T) (zX (insert i T)) ∧
    zX (insert i T) = ctx.normal m
      (FreeGroup.mk (zA T i).1 * (zE T i ^ n)⁻¹ *
        FreeGroup.mk (zA T i).2.1 * FreeGroup.mk (zA T i).2.2) ∧
    ∀ j ∈ (Finset.univ \ T).erase i,
      Ar63 m n r E i j (zH j) (zX (insert i T))
        (zA T j) (zE T j) (ZJ j) (z4 T j) (zS T j)
        (zA (insert i T) j) (zE (insert i T) j)
        (z4 (insert i T) j) (zS (insert i T) j)
  pf_sides:∀ T i,Ar61 m n r zH zX zA zE
    T i (Zv T i) (Ze T i)
theorem Ar31.source:type_of% @Ar31.pf_source := @Ar31.pf_source
theorem Ar31.graph:type_of% @Ar31.pf_graph := @Ar31.pf_graph
theorem Ar31.ordered:type_of% @Ar31.pf_ordered := @Ar31.pf_ordered
theorem Ar31.complete:type_of% @Ar31.pf_complete := @Ar31.pf_complete
theorem Ar31.original_bounds:type_of% @Ar31.pf_original_bounds := @Ar31.pf_original_bounds
theorem Ar31.stage:type_of% @Ar31.pf_stage := @Ar31.pf_stage
theorem Ar31.face:type_of% @Ar31.pf_face := @Ar31.pf_face
theorem Ar31.sides:type_of% @Ar31.pf_sides := @Ar31.pf_sides
theorem Ar31.build:type_of% @Ar31.mk := @Ar31.mk
private structure Ar34 (m n r N:ℕ) [ctx:Input n r]
    (E:Fin N → Fin N → Prop) (zH:Fin N → ℕ)
    (zX:Finset (Fin N) → FreeGroup (Fin m))
    (zA:Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (zE:Finset (Fin N) → Fin N → FreeGroup (Fin m))
    (zj:Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (zD:Finset (Fin N) → Fin N → FreeGroup (Fin m))
    (zO zL:Finset (Fin N) → Fin N → List (Fin m × Bool))
    (zV:Fin N → Bool → List (Fin m × Bool))
    (zK:Fin N → Bool → FreeGroup (Fin m)):Prop where
  pf_side:∀ T j,Ar61 m n r zH zX zA zE
    T j (zj T j) (zD T j)
  pf_ordered:∀ T,StrictMono (fun j => (zj T j).1.length)
  pf_core_relator:∀ j b,zK j b ^ n ∈ ctx.relators m
  pf_core_period_length:∀ j b,(zK j b).toWord.length = zH j
  pf_core_fractional:∀ j b,∃ K:ℕ,
    zV j b <+: (List.replicate K (zK j b).toWord).flatten
  pf_core_long:∀ j b,16 * zH j ≤ (zV j b).length
  pf_core_decomposition:∀ T j,(zj T j).2.1 = zO T j ++
    zV j (if j ∈ T then true else false) ++ zL T j
  pf_face:∀ T i,i ∉ T → ∀ j,j ≠ i →
    Ar63 m n r E i j (zH j) (zX (insert i T))
      (zj T j) (zD T j) (zV j (if j ∈ T then true else false))
      (zO T j) (zL T j) (zj (insert i T) j) (zD (insert i T) j)
      (zO (insert i T) j) (zL (insert i T) j)
  pf_processed_diagram:∀ T j,j ∈ T →
    ∃ p d₁ d₂ d₃ e:FreeGroup (Fin m),∃ middle tail:List (Fin m × Bool),
      Ar36 m n r (zA (T.erase j) j).1
        ((zE (T.erase j) j ^ n)⁻¹ * FreeGroup.mk (zA (T.erase j) j).2.1).toWord
        (zX T) p d₁ d₂ d₃ e (zD T j) middle tail (zj T j) (zH j)
theorem Ar34.side:type_of% @Ar34.pf_side := @Ar34.pf_side
theorem Ar34.ordered:type_of% @Ar34.pf_ordered := @Ar34.pf_ordered
theorem Ar34.core_relator:type_of% @Ar34.pf_core_relator := @Ar34.pf_core_relator
theorem Ar34.core_period_length:type_of% @Ar34.pf_core_period_length := @Ar34.pf_core_period_length
theorem Ar34.core_fractional:type_of% @Ar34.pf_core_fractional := @Ar34.pf_core_fractional
theorem Ar34.core_long:type_of% @Ar34.pf_core_long := @Ar34.pf_core_long
theorem Ar34.core_decomposition:type_of% @Ar34.pf_core_decomposition := @Ar34.pf_core_decomposition
theorem Ar34.face:type_of% @Ar34.pf_face := @Ar34.pf_face
theorem Ar34.processed_diagram:type_of% @Ar34.pf_processed_diagram := @Ar34.pf_processed_diagram
theorem Ar34.build:type_of% @Ar34.mk := @Ar34.mk
private structure Ar32 (m n N:ℕ)
    (zH:Fin N → ℕ)
    (zj:Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (cost:Fin N → Bool → Bool → Bool → ℚ):Prop where
  pf_period_pos:∀ j,0 < zH j
  pf_represents:∀ j own T l q,T ⊆ Finset.univ.erase j →
    (∀ i,i ⋖ j → (i ∈ T ↔ l = true)) →
    (∀ i,j ⋖ i → (i ∈ T ↔ q = true)) →
    ((zj (if own then insert j T else T) j).2.1.length:ℚ) /
      (zH j:ℚ) = cost j l own q
  pf_rectangle:∀ j own,cost j false own false + cost j true own true =
    cost j true own false + cost j false own true
  pf_left_boundary:∀ j,(∀ i,¬i ⋖ j) → ∀ own q,cost j false own q = cost j true own q
  pf_right_boundary:∀ j,(∀ i,¬j ⋖ i) → ∀ l own,cost j l own false = cost j l own true
  pf_lower:∀ j l own q,16 ≤ cost j l own q
  pf_complement_budget:∀ j l q,
    (n:ℚ) - 30 < cost j l false q + cost j l true q ∧
    cost j l false q + cost j l true q < (n:ℚ) + 30
  pf_diameter:∀ j own l q l' q',
    cost j l own q < cost j l' own q' + 62 ∧
    cost j l' own q' < cost j l own q + 62
theorem Ar32.period_pos:type_of% @Ar32.pf_period_pos := @Ar32.pf_period_pos
theorem Ar32.represents:type_of% @Ar32.pf_represents := @Ar32.pf_represents
theorem Ar32.rectangle:type_of% @Ar32.pf_rectangle := @Ar32.pf_rectangle
theorem Ar32.left_boundary:type_of% @Ar32.pf_left_boundary := @Ar32.pf_left_boundary
theorem Ar32.right_boundary:type_of% @Ar32.pf_right_boundary := @Ar32.pf_right_boundary
theorem Ar32.lower:type_of% @Ar32.pf_lower := @Ar32.pf_lower
theorem Ar32.complement_budget:type_of% @Ar32.pf_complement_budget := @Ar32.pf_complement_budget
theorem Ar32.diameter:type_of% @Ar32.pf_diameter := @Ar32.pf_diameter
theorem Ar32.build:type_of% @Ar32.mk := @Ar32.mk
private structure Ar33 (m n r N:ℕ) [ctx:Input n r]
    (zH:Fin N → ℕ) (zX:Finset (Fin N) → FreeGroup (Fin m))
    (zj:Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (zD:Finset (Fin N) → Fin N → FreeGroup (Fin m))
    (a t:ℕ) (ha:a + 1 < N) (b₁:Bool) (threshold:ℕ → ℚ)
    (g:ℕ → Bool) (mask:Finset (Fin N)) (W:FreeGroup (Fin m)):Prop where
  pf_end_pos:1 ≤ t
  pf_end_bound:a + t < N
  pf_first:g (a + 1) = b₁
  pf_before:∀ p,p < a → g p = false
  pf_after:∀ p,a + t < p → g p = false
  pf_mask_eq:mask = Finset.univ.filter (fun i:Fin N => g i.val = true)
  pf_word_eq:W = zX mask
  pf_canonical:W ∈ ctx.canonical m
  pf_ordered:StrictMono (fun i => (zj mask i).1.length)
  pf_toggle:∀ i:Fin N,
    turn m n r ctx W (zX (if i ∈ mask then mask.erase i else insert i mask)) ∧
    zX (if i ∈ mask then mask.erase i else insert i mask) = ctx.normal m
      (FreeGroup.mk (zj mask i).1 * (zD mask i ^ n)⁻¹ *
        FreeGroup.mk (zj mask i).2.1 * FreeGroup.mk (zj mask i).2.2)
  pf_initial :
    let i:Fin N := ⟨a,by omega⟩
    let j:Fin N := ⟨a + 1,ha⟩
    ((zj mask j).2.1.length:ℚ) / (zH j:ℚ) ≤
      ((zj (if i ∈ mask then mask.erase i else insert i mask) j).2.1.length:ℚ) / (zH j:ℚ) ∧
    (((zj mask j).2.1.length:ℚ) / (zH j:ℚ) =
      ((zj (if i ∈ mask then mask.erase i else insert i mask) j).2.1.length:ℚ) / (zH j:ℚ) →
      g a = false)
  pf_rows:∀ q (hq:1 ≤ q) (hqt:q < t),
    let j:Fin N := ⟨a + q,by omega⟩
    let k:Fin N := ⟨a + q + 1,by omega⟩
    ((zj mask j).2.1.length:ℚ) / (zH j:ℚ) ≤ threshold q ∧
      threshold q < ((zj (if k ∈ mask then mask.erase k else insert k mask) j).2.1.length:ℚ) /
        (zH j:ℚ)
  pf_terminal:∀ VZ:a + t + 1 < N,
    let j:Fin N := ⟨a + t,pf_end_bound⟩
    let k:Fin N := ⟨a + t + 1,VZ⟩
    (((zj mask j).2.1.length:ℚ) / (zH j:ℚ) ≤ threshold t ↔
      ((zj (if k ∈ mask then mask.erase k else insert k mask) j).2.1.length:ℚ) /
        (zH j:ℚ) ≤ threshold t)
theorem Ar33.end_pos:type_of% @Ar33.pf_end_pos := @Ar33.pf_end_pos
theorem Ar33.end_bound:type_of% @Ar33.pf_end_bound := @Ar33.pf_end_bound
theorem Ar33.first:type_of% @Ar33.pf_first := @Ar33.pf_first
theorem Ar33.before:type_of% @Ar33.pf_before := @Ar33.pf_before
theorem Ar33.after:type_of% @Ar33.pf_after := @Ar33.pf_after
theorem Ar33.mask_eq:type_of% @Ar33.pf_mask_eq := @Ar33.pf_mask_eq
theorem Ar33.word_eq:type_of% @Ar33.pf_word_eq := @Ar33.pf_word_eq
theorem Ar33.canonical:type_of% @Ar33.pf_canonical := @Ar33.pf_canonical
theorem Ar33.ordered:type_of% @Ar33.pf_ordered := @Ar33.pf_ordered
theorem Ar33.toggle:type_of% @Ar33.pf_toggle := @Ar33.pf_toggle
theorem Ar33.initial:type_of% @Ar33.pf_initial := @Ar33.pf_initial
theorem Ar33.rows:type_of% @Ar33.pf_rows := @Ar33.pf_rows
theorem Ar33.terminal:type_of% @Ar33.pf_terminal := @Ar33.pf_terminal
theorem Ar33.build:type_of% @Ar33.mk := @Ar33.mk
private structure Ar67 (m n s N:ℕ) [ctx:Input n s]
    (sequence:ℕ → Bool) (zH:Fin N → ℕ)
    (zX:Finset (Fin N) → FreeGroup (Fin m))
    (zj:Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (zD:Finset (Fin N) → Fin N → FreeGroup (Fin m))
    (zO zL:Finset (Fin N) → Fin N → List (Fin m × Bool))
    (z9:Fin N → Fin N → Prop)
    (zU zR:Fin N → Bool → Prop):Prop where
  pf_interaction:∀ i j,z9 i j ↔ i ≠ j ∧
    ∃ T:Finset (Fin N),T ⊆ {i,j} ∧
      (((zO T j).length ≠
          (zO (if i ∈ T then T.erase i else insert i T) j).length ∨
        (zL T j).length ≠
          (zL (if i ∈ T then T.erase i else insert i T) j).length) ∨
      ((zO T i).length ≠
          (zO (if j ∈ T then T.erase j else insert j T) i).length ∨
        (zL T i).length ≠
          (zL (if j ∈ T then T.erase j else insert j T) i).length))
  pf_right:∀ j own,zR j own ↔
    (∀ i,¬j ⋖ i) ∨
    (own = false ∧ ∀ i,j ⋖ i → ¬z9 j i) ∨
    ∃ (ha:j.val + 1 < N) (t:ℕ) (g:ℕ → Bool)
      (mask:Finset (Fin N)) (W:FreeGroup (Fin m))
      (yP:Ar33 m n s N zH zX zj zD
        j.val t ha own (fun q => (n:ℚ) / 2 + 77 + if sequence q then 31 else 0)
        g mask W),
      (∀ i k:Fin N,i ⋖ k → j.val ≤ i.val → k.val ≤ j.val + t → z9 i k) ∧
      ((zj mask ⟨j.val + t,yP.end_bound⟩).2.1.length:ℚ) /
        (zH ⟨j.val + t,yP.end_bound⟩:ℚ) ≤
          (n:ℚ) / 2 + 77 + if sequence t then 31 else 0
  pf_left:∀ j own,zU j own ↔
    (∀ i,¬i ⋖ j) ∨
    (own = false ∧ ∀ i,i ⋖ j → ¬z9 i j) ∨
    let inverseOcc := fun x:List (Fin m × Bool) × List (Fin m × Bool) ×
        List (Fin m × Bool) =>
      (FreeGroup.invRev x.2.2,FreeGroup.invRev x.2.1,FreeGroup.invRev x.1)
    let inverseWords := fun T:Finset (Fin N) => (zX (T.image Fin.rev))⁻¹
    let inverseMarks := fun T k => inverseOcc (zj (T.image Fin.rev) k.rev)
    let inverseRoots := fun T k =>
      (FreeGroup.mk (zj (T.image Fin.rev) k.rev).2.1)⁻¹ *
        (zD (T.image Fin.rev) k.rev)⁻¹ *
          FreeGroup.mk (zj (T.image Fin.rev) k.rev).2.1
    ∃ (ha:j.rev.val + 1 < N) (t:ℕ) (g:ℕ → Bool)
      (mask:Finset (Fin N)) (W:FreeGroup (Fin m))
      (yP:Ar33 m n s N (fun k => zH k.rev)
        inverseWords inverseMarks inverseRoots j.rev.val t ha own
        (fun q => (n:ℚ) / 2 + 77 + if sequence q then 31 else 0) g mask W),
      (∀ i k:Fin N,i ⋖ k → j.rev.val ≤ i.val → k.val ≤ j.rev.val + t →
        z9 k.rev i.rev) ∧
      ((inverseMarks mask ⟨j.rev.val + t,yP.end_bound⟩).2.1.length:ℚ) /
        (zH (⟨j.rev.val + t,yP.end_bound⟩:Fin N).rev:ℚ) ≤
          (n:ℚ) / 2 + 77 + if sequence t then 31 else 0
theorem Ar67.interaction:type_of% @Ar67.pf_interaction := @Ar67.pf_interaction
theorem Ar67.right:type_of% @Ar67.pf_right := @Ar67.pf_right
theorem Ar67.left:type_of% @Ar67.pf_left := @Ar67.pf_left
theorem Ar67.build:type_of% @Ar67.mk := @Ar67.mk
private structure Ar78 (m n r:ℕ) [ctx:Input n r]
    (a shifted:FreeGroup (Fin m)) (positive negative:List (Fin m × Bool))
    (Iu Iv Fu Fv:ℕ) (u₀ v₀ c d:List (Fin m × Bool)):Prop where
  pf_relator:shifted ^ n ∈ ctx.relators m
  pf_period_length:shifted.toWord.length = a.toWord.length
  pf_positive_prefix:positive <+: (a ^ n).toWord.rotate Iu
  pf_negative_prefix:negative <+: FreeGroup.invRev ((a ^ n).toWord.rotate Iv)
  pf_positive_end:Fu = Iu + positive.length
  pf_negative_end:Fv + negative.length = Iv + (a ^ n).toWord.length
  pf_endpoint_sum:Fu + Fv = Iu + Iv + (a ^ n).toWord.length
  pf_start_arc:Iu < Iv + 46 * a.toWord.length ∧ Iv < Iu + 46 * a.toWord.length
  pf_end_arc:Fu < Fv + 46 * a.toWord.length ∧ Fv < Fu + 46 * a.toWord.length
  pf_midpoint_period:shifted.toWord = a.toWord.rotate ((Iu + Iv + 1) / 2)
  pf_frame:(shifted ^ n).toWord = u₀ ++ d ++ FreeGroup.invRev v₀ ++ c
  pf_start_cap:c.length = (Iu + Iv) % 2
  pf_end_cap:d.length = (Fu + Fv) % 2
  pf_start_cap_short:c.length ≤ 1
  pf_end_cap_short:d.length ≤ 1
  pf_middle_length:u₀.length = (Fu + Fv) / 2 - (Iu + Iv + 1) / 2
  pf_equal_middle_lengths:v₀.length = u₀.length
  pf_one_period:shifted.toWord.length ≤ u₀.length
theorem Ar78.relator:type_of% @Ar78.pf_relator := @Ar78.pf_relator
theorem Ar78.period_length:type_of% @Ar78.pf_period_length := @Ar78.pf_period_length
theorem Ar78.positive_prefix:type_of% @Ar78.pf_positive_prefix := @Ar78.pf_positive_prefix
theorem Ar78.negative_prefix:type_of% @Ar78.pf_negative_prefix := @Ar78.pf_negative_prefix
theorem Ar78.positive_end:type_of% @Ar78.pf_positive_end := @Ar78.pf_positive_end
theorem Ar78.negative_end:type_of% @Ar78.pf_negative_end := @Ar78.pf_negative_end
theorem Ar78.endpoint_sum:type_of% @Ar78.pf_endpoint_sum := @Ar78.pf_endpoint_sum
theorem Ar78.start_arc:type_of% @Ar78.pf_start_arc := @Ar78.pf_start_arc
theorem Ar78.end_arc:type_of% @Ar78.pf_end_arc := @Ar78.pf_end_arc
theorem Ar78.midpoint_period:type_of% @Ar78.pf_midpoint_period := @Ar78.pf_midpoint_period
theorem Ar78.frame:type_of% @Ar78.pf_frame := @Ar78.pf_frame
theorem Ar78.start_cap:type_of% @Ar78.pf_start_cap := @Ar78.pf_start_cap
theorem Ar78.end_cap:type_of% @Ar78.pf_end_cap := @Ar78.pf_end_cap
theorem Ar78.start_cap_short:type_of% @Ar78.pf_start_cap_short := @Ar78.pf_start_cap_short
theorem Ar78.end_cap_short:type_of% @Ar78.pf_end_cap_short := @Ar78.pf_end_cap_short
theorem Ar78.middle_length:type_of% @Ar78.pf_middle_length := @Ar78.pf_middle_length
theorem Ar78.equal_middle_lengths:type_of% @Ar78.pf_equal_middle_lengths := @Ar78.pf_equal_middle_lengths
theorem Ar78.one_period:type_of% @Ar78.pf_one_period := @Ar78.pf_one_period
theorem Ar78.build:type_of% @Ar78.mk := @Ar78.mk
private structure Ar77 (m n s N:ℕ) [ctx:Input n s]
    (zH:Fin N → ℕ)
    (zX:Finset (Fin N) → FreeGroup (Fin m))
    (zA:Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (zE:Finset (Fin N) → Fin N → FreeGroup (Fin m))
    (zj:Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (zD:Finset (Fin N) → Fin N → FreeGroup (Fin m))
    (zO:Finset (Fin N) → Fin N → List (Fin m × Bool))
    (cost:Fin N → Bool → Bool → Bool → ℚ)
    (Zq:Fin N → Bool → Bool × Bool)
    (Zw:Fin N → Bool → Finset (Fin N)) (choice:ℕ → Bool):Prop where
  pf_winner:∀ j:Fin N,
    cost j (Zq j (choice j.val)).1 (choice j.val) (Zq j (choice j.val)).2 ≤
      cost j (Zq j (!(choice j.val))).1 (!(choice j.val))
        (Zq j (!(choice j.val))).2
  pf_tie:∀ j:Fin N,
    cost j (Zq j false).1 false (Zq j false).2 =
      cost j (Zq j true).1 true (Zq j true).2 →
    let U := Zw j false
    let V := Zw j true
    ∃ qP Qd qC qw middle:List (Fin m × Bool),
    ∃ cycles Iu Iv Fu Fv:ℕ,∃ shifted:FreeGroup (Fin m),
    ∃ u₀ v₀ c d:List (Fin m × Bool),
    ∃ p d₁ d₂ d₃ e:FreeGroup (Fin m),∃ tail:List (Fin m × Bool),
      Ar36 m n s (zA V j).1
        ((zE V j ^ n)⁻¹ * FreeGroup.mk (zA V j).2.1).toWord
        (zX (insert j V)) p d₁ d₂ d₃ e (zD (insert j V) j) middle tail
        (zj (insert j V) j) (zH j) ∧
      qP = d₂.toWord ∧ Qd = e.toWord ∧
      (zj (insert j V) j).1 ++ qC = p.toWord ++ d₃.toWord ∧
      ((zE V j ^ n)⁻¹ * FreeGroup.mk (zA V j).2.1).toWord =
        qP ++ middle ++ Qd ∧
      (zj (insert j V) j).2.1 = qC ++ middle ++ qw ∧
      16 * zH j ≤ middle.length ∧
      qP.length < 15 * zH j ∧ Qd.length < 15 * zH j ∧
      qC.length < 15 * zH j ∧ qw.length < 15 * zH j ∧
      Iu + (zO U j).length = cycles * (zE V j ^ n).toWord.length +
        (zO V j).length ∧
      Iv + qP.length = cycles * (zE V j ^ n).toWord.length +
        qC.length ∧
      Ar78 m n s (zE V j) shifted
        (zj U j).2.1 (zj (insert j V) j).2.1 Iu Iv Fu Fv u₀ v₀ c d ∧
      (let g9:Finset (List (Fin m × Bool)) :=
        {u₀,FreeGroup.invRev u₀,c ++ u₀,u₀ ++ d,
          FreeGroup.invRev u₀ ++ FreeGroup.invRev c,
          FreeGroup.invRev d ++ FreeGroup.invRev u₀}
       let gP:Finset (List (Fin m × Bool)) :=
        {v₀,FreeGroup.invRev v₀,FreeGroup.invRev c ++ v₀,v₀ ++ FreeGroup.invRev d,
          FreeGroup.invRev v₀ ++ c,d ++ FreeGroup.invRev v₀}
       let zaE:Finset (ℕ ×ₗ List (Fin m ×ₗ Bool)) :=
         g9.image (fun w => toLex (w.length,w.map toLex))
       let zaS:Finset (ℕ ×ₗ List (Fin m ×ₗ Bool)) :=
         gP.image (fun w => toLex (w.length,w.map toLex))
       ∃ key:ℕ ×ₗ List (Fin m ×ₗ Bool),
         IsLeast (↑(zaE ∆ zaS):Set (ℕ ×ₗ List (Fin m ×ₗ Bool))) key ∧
           (choice j.val = false ↔ key ∈ zaE))
theorem Ar77.winner:type_of% @Ar77.pf_winner := @Ar77.pf_winner
theorem Ar77.tie:type_of% @Ar77.pf_tie := @Ar77.pf_tie
theorem Ar77.build:type_of% @Ar77.mk := @Ar77.mk
private structure Ar68 (m n s N:ℕ) [ctx:Input n s] (A:FreeGroup (Fin m))
    (zH:Fin N → ℕ)
    (ZJ:Fin N → List (Fin m × Bool)) (z8:Fin N → FreeGroup (Fin m))
    (zX:Finset (Fin N) → FreeGroup (Fin m))
    (zA:Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (zE:Finset (Fin N) → Fin N → FreeGroup (Fin m))
    (z4 zS:Finset (Fin N) → Fin N → List (Fin m × Bool))
    (Zv:Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (Ze:Finset (Fin N) → Fin N → FreeGroup (Fin m))
    (zj:Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (zD:Finset (Fin N) → Fin N → FreeGroup (Fin m))
    (zO zL:Finset (Fin N) → Fin N → List (Fin m × Bool))
    (zV:Fin N → Bool → List (Fin m × Bool))
    (zK:Fin N → Bool → FreeGroup (Fin m))
    (cost:Fin N → Bool → Bool → Bool → ℚ)
    (z9:Fin N → Fin N → Prop)
    (zU zR:Fin N → Bool → Prop)
    (Zq:Fin N → Bool → Bool × Bool)
    (Zw:Fin N → Bool → Finset (Fin N)):Prop where
  pf_family:Ar31 m n s N A
    (fun i j:Fin N => i.val + 1 = j.val ∨ j.val + 1 = i.val)
    zH ZJ z8 zX zA zE z4 zS Zv Ze
  pf_signed:Ar34 m n s N
    (fun i j:Fin N => i.val + 1 = j.val ∨ j.val + 1 = i.val)
    zH zX zA zE zj zD zO zL
    zV zK
  pf_tables:Ar32 m n N zH zj cost
  pf_policy:Ar67 m n s N ctx.sequence zH
    zX zj zD zO zL z9 zU zR
  pf_minimum_allowed:∀ j own,zU j (Zq j own).1 ∧
    zR j (Zq j own).2
  pf_minimum_le:∀ j own (p:Bool × Bool),zU j p.1 ∧ zR j p.2 →
    cost j (Zq j own).1 own (Zq j own).2 ≤ cost j p.1 own p.2
  pf_corner:∀ j own i,i ∈ Zw j own ↔
    (i ⋖ j ∧ (Zq j own).1 = true) ∨ (j ⋖ i ∧ (Zq j own).2 = true)
theorem Ar68.family:type_of% @Ar68.pf_family := @Ar68.pf_family
theorem Ar68.signed:type_of% @Ar68.pf_signed := @Ar68.pf_signed
theorem Ar68.tables:type_of% @Ar68.pf_tables := @Ar68.pf_tables
theorem Ar68.policy:type_of% @Ar68.pf_policy := @Ar68.pf_policy
theorem Ar68.minimum_allowed:type_of% @Ar68.pf_minimum_allowed := @Ar68.pf_minimum_allowed
theorem Ar68.minimum_le:type_of% @Ar68.pf_minimum_le := @Ar68.pf_minimum_le
theorem Ar68.corner:type_of% @Ar68.pf_corner := @Ar68.pf_corner
theorem Ar68.build:type_of% @Ar68.mk := @Ar68.mk
private structure Ar79 (m n s N:ℕ) [ctx:Input n s] (A:FreeGroup (Fin m))
    (zH:Fin N → ℕ)
    (ZJ:Fin N → List (Fin m × Bool)) (z8:Fin N → FreeGroup (Fin m))
    (zX:Finset (Fin N) → FreeGroup (Fin m))
    (zA:Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (zE:Finset (Fin N) → Fin N → FreeGroup (Fin m))
    (z4 zS:Finset (Fin N) → Fin N → List (Fin m × Bool))
    (Zv:Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (Ze:Finset (Fin N) → Fin N → FreeGroup (Fin m))
    (zj:Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (zD:Finset (Fin N) → Fin N → FreeGroup (Fin m))
    (zO zL:Finset (Fin N) → Fin N → List (Fin m × Bool))
    (zV:Fin N → Bool → List (Fin m × Bool))
    (zK:Fin N → Bool → FreeGroup (Fin m))
    (cost:Fin N → Bool → Bool → Bool → ℚ)
    (z9:Fin N → Fin N → Prop)
    (zU zR:Fin N → Bool → Prop)
    (Zq:Fin N → Bool → Bool × Bool)
    (Zw:Fin N → Bool → Finset (Fin N)) (choice:ℕ → Bool):Prop extends
      Ar68 m n s N A zH ZJ z8 zX zA
        zE z4 zS Zv Ze zj zD zO
        zL zV zK cost z9 zU zR Zq Zw,
      Ar77 m n s N zH zX zA zE
        zj zD zO cost Zq Zw choice where
theorem Ar79.asAr68:type_of% @Ar79.toAr68 := @Ar79.toAr68
theorem Ar79.asAr77:type_of% @Ar79.toAr77 := @Ar79.toAr77
theorem Ar79.build:type_of% @Ar79.mk := @Ar79.mk
end ART
namespace ART.StageRaw
private def large {m:ℕ} (n:ℕ) (R:Set (FreeGroup (Fin m))) (q:ℚ)
    (A:FreeGroup (Fin m)):Prop :=
  ∃ a:FreeGroup (Fin m),IsPrimitive a ∧
    FreeGroup.IsCyclicallyReduced a.toWord ∧ a ^ n ∈ R ∧
    ∃ k:ℕ,∃ u:List (Fin m × Bool),
      u <:+: (List.replicate k a.toWord).flatten ∧ u <:+: A.toWord ∧
        q * (a.toWord.length:ℚ) < (u.length:ℚ)
private def cyclicSub {m:ℕ} (b a:FreeGroup (Fin m)):Prop :=
  ∃ i:ℕ,(List.replicate 15 b.toWord).flatten <:+: a.toWord.rotate i
private def cyclic {m:ℕ} (n:ℕ) (C history:Set (FreeGroup (Fin m)))
    (a:FreeGroup (Fin m)):Prop :=
  FreeGroup.IsCyclicallyReduced a.toWord ∧
    (∃ A ∈ C,(List.replicate 15 a.toWord).flatten <:+: A.toWord) ∧
    ∃ b:FreeGroup (Fin m),∃ k:ℕ,IsPrimitive b ∧ 0 < k ∧ a = b ^ k ∧
      b ^ n ∉ history
private def bounded (m n:ℕ) (x:FreeGroup (Fin m)):Prop :=
  ∀ (i:Fin m) (b:Bool) (k:ℕ),
    List.replicate k (i,b) <:+: x.toWord → k ≤ n / 2
private noncomputable def Ar89:ℕ → Bool :=
  Classical.epsilon (fun sequence:ℕ → Bool =>
    ∀ start period,0 < period →
      ∃ j,j ≤ period ∧ sequence (start + j) ≠ sequence (start + period + j))
private def winnerOutput (m n s:ℕ) (ctx:Input n s) (A B:FreeGroup (Fin m)):Prop :=
  letI:Input n s := ctx
  A ∈ ctx.canonical m ∧ ¬large n (ctx.relators m) ((n:ℚ) - 123) A ∧
      ∃ (N:ℕ) (zH:Fin N → ℕ),
      ∃ ZJ:Fin N → List (Fin m × Bool),∃ z8:Fin N → FreeGroup (Fin m),
      ∃ zX:Finset (Fin N) → FreeGroup (Fin m),
      ∃ zA:Finset (Fin N) → Fin N →
        List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool),
      ∃ zE:Finset (Fin N) → Fin N → FreeGroup (Fin m),
      ∃ z4 zS:Finset (Fin N) → Fin N → List (Fin m × Bool),
      ∃ Zv:Finset (Fin N) → Fin N →
        List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool),
      ∃ Ze:Finset (Fin N) → Fin N → FreeGroup (Fin m),
      ∃ zj:Finset (Fin N) → Fin N →
        List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool),
      ∃ zD:Finset (Fin N) → Fin N → FreeGroup (Fin m),
      ∃ zO zL:Finset (Fin N) → Fin N → List (Fin m × Bool),
      ∃ zV:Fin N → Bool → List (Fin m × Bool),
      ∃ zK:Fin N → Bool → FreeGroup (Fin m),
      ∃ cost:Fin N → Bool → Bool → Bool → ℚ,
      ∃ z9:Fin N → Fin N → Prop,
      ∃ zU zR:Fin N → Bool → Prop,
      ∃ Zq:Fin N → Bool → Bool × Bool,
      ∃ Zw:Fin N → Bool → Finset (Fin N),∃ choice:ℕ → Bool,
        Ar79 m n s N A zH ZJ z8 zX zA zE
        z4 zS Zv Ze zj zD zO zL
        zV zK cost z9 zU zR Zq Zw choice ∧
          B = zX (Finset.univ.filter (fun i:Fin N => choice i.val = true))
private structure Data where
  relators:(m:ℕ) → Set (FreeGroup (Fin m))
  history:(m:ℕ) → Set (FreeGroup (Fin m))
  canonical:(m:ℕ) → Set (FreeGroup (Fin m))
  normal:(m:ℕ) → FreeGroup (Fin m) → FreeGroup (Fin m)
private noncomputable def Ar90 {m:ℕ}
    (C R:Set (FreeGroup (Fin m))) (x:FreeGroup (Fin m)):FreeGroup (Fin m) :=
  Classical.epsilon (fun y:FreeGroup (Fin m) => y ∈ C ∧
    QuotientGroup.mk' (Subgroup.normalClosure R) y =
      QuotientGroup.mk' (Subgroup.normalClosure R) x)
private noncomputable abbrev ofPrevious (n s:ℕ) (previous:Data)
    (zg0:(m:ℕ) → Set (FreeGroup (Fin m))):Input n s where
  canonical := previous.canonical
  normal := previous.normal
  relators := zg0
  oldRelators := previous.history
  sequence := Ar89
private def zeroStage:Data where
  relators := fun _ => {1}
  history := fun _ => {1}
  canonical := fun _ => Set.univ
  normal := fun _ x => x
private def Ar112 (n m:ℕ):Set (FreeGroup (Fin m)) :=
  {x | ∃ a:FreeGroup (Fin m),a.toWord.length = 1 ∧ x = a ^ n}
private noncomputable def oneStage (n:ℕ):Data where
  relators := Ar112 n
  history := fun m => {1} ∪ Ar112 n m
  canonical := fun m => {x | bounded m n x}
  normal := fun m => Ar90 {x | bounded m n x} ({1} ∪ Ar112 n m)
private def nextRelators (n s:ℕ) (previous:Data) (m:ℕ):Set (FreeGroup (Fin m)) :=
  if s = 2 then
    {x | ∃ a:FreeGroup (Fin m),IsPrimitive a ∧ 1 < a.toWord.length ∧
      x = a ^ n ∧ cyclic n (previous.canonical m) (previous.history m) x ∧
      ∀ b:FreeGroup (Fin m),FreeGroup.IsCyclicallyReduced b.toWord → b ≠ 1 →
        ¬cyclicSub b a}
  else
    {x | ∃ a:FreeGroup (Fin m),IsPrimitive a ∧ x = a ^ n ∧
      cyclic n (previous.canonical m) (previous.history m) x ∧
      ∀ b:FreeGroup (Fin m),IsPrimitive b → FreeGroup.IsCyclicallyReduced b.toWord →
        cyclicSub b a → b ^ n ∈ previous.history m}
private noncomputable def nextStage (n s:ℕ) (previous:Data):Data :=
  let zg0 := nextRelators n s previous
  let currentHistory := fun m => previous.history m ∪ zg0 m
  let ctx := ofPrevious n s previous zg0
  let currentCanonical := fun m => {B:FreeGroup (Fin m) |
    ∃ A:FreeGroup (Fin m),A ∈ previous.canonical m ∧
      ¬large n (zg0 m) ((n:ℚ) / 2 + 46) A ∧ winnerOutput m n s ctx A B}
  { relators := zg0
    history := currentHistory
    canonical := currentCanonical
    normal := fun m => Ar90 (currentCanonical m) (currentHistory m) }
private noncomputable def stage (n:ℕ):ℕ → Data :=
  Nat.rec zeroStage (fun r previous => if r = 0 then oneStage n else nextStage n (r + 1) previous)
private noncomputable abbrev input (n s:ℕ):Input n s :=
  ofPrevious n s (stage n (s - 1)) (stage n s).relators
theorem history_succ (n r m:ℕ) :
    (stage n (r + 1)).history m = (stage n r).history m ∪ (stage n (r + 1)).relators m := by
  cases r <;> rfl
theorem normal_succ (n r m:ℕ) (x:FreeGroup (Fin m)) :
    (stage n (r + 1)).normal m x = Ar90
      ((stage n (r + 1)).canonical m) ((stage n (r + 1)).history m) x := by
  cases r <;> rfl
theorem history_eq (n r m:ℕ) :
    (stage n r).history m = ⋃ i ≤ r,(stage n i).relators m := by
  induction r with
  | zero => simp [stage,zeroStage]
  | succ r ih =>
      rw [history_succ,ih,Set.biUnion_le_succ]
theorem bl999 (n r m:ℕ) (x:FreeGroup (Fin m)) :
    (stage n (r + 1)).normal m x = Classical.epsilon (fun y =>
      y ∈ (stage n (r + 1)).canonical m ∧
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r + 1,(stage n i).relators m)) y =
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r + 1,(stage n i).relators m)) x) := by
  rw [normal_succ,Ar90,history_eq]
end ART.StageRaw
namespace ART
private noncomputable instance instStageInput (n s:ℕ):StageRaw.Input n s := StageRaw.input n s
private noncomputable abbrev canonicalWords {m:ℕ} (n r:ℕ):Set (FreeGroup (Fin m)) :=
  (StageRaw.stage n r).canonical m
theorem bl114 (m n:ℕ):canonicalWords (m := m) n 0 = Set.univ := by
  rfl
private noncomputable abbrev rankRels {m:ℕ} (n r:ℕ):Set (FreeGroup (Fin m)) :=
  (StageRaw.stage n r).relators m
theorem relators_zero (m n:ℕ):rankRels (m := m) n 0 = {1} := by
  rfl
theorem bl1279 (m n:ℕ) :
    Subgroup.normalClosure (⋃ i ≤ 0,rankRels (m := m) n i) = ⊥ := by
  have hset:(⋃ i ≤ 0,rankRels (m := m) n i) = {1} := by
    ext x
    simp [relators_zero]
  rw [hset]
  exact Subgroup.normalClosure_eq_bot_iff.mpr Set.Subset.rfl
private noncomputable def Ar10 {m:ℕ} (n r:ℕ):FreeGroup (Fin m) → Prop :=
  fun a => if r = 0 then FreeGroup.IsCyclicallyReduced a.toWord else
    StageRaw.cyclic n ((StageRaw.stage n r).canonical m) ((StageRaw.stage n r).history m) a
theorem bl848 {m:ℕ} (n:ℕ) (a:FreeGroup (Fin m)) :
    Ar10 n 0 a ↔ FreeGroup.IsCyclicallyReduced a.toWord := by
  rfl
theorem bl847 {m:ℕ} (n i:ℕ) (hi:0 < i)
    (a:FreeGroup (Fin m)) :
    Ar10 n i a ↔ FreeGroup.IsCyclicallyReduced a.toWord ∧
      (∃ A ∈ canonicalWords n i,
        (List.replicate 15 a.toWord).flatten <:+: A.toWord) ∧
      ∃ b:FreeGroup (Fin m),∃ k:ℕ,IsPrimitive b ∧ 0 < k ∧ a = b ^ k ∧
        b ^ n ∉ (⋃ j ≤ i,rankRels n j) := by
  simp only [Ar10,if_neg (Nat.ne_of_gt hi),StageRaw.cyclic,
    canonicalWords,rankRels,← StageRaw.history_eq]
private noncomputable def Ar9 {m:ℕ} :
    FreeGroup (Fin m) → FreeGroup (Fin m) → Prop :=
  StageRaw.cyclicSub
theorem bl840 {m:ℕ} (b a:FreeGroup (Fin m)) :
    Ar9 b a ↔ ∃ i:ℕ,
      (List.replicate 15 b.toWord).flatten <:+: a.toWord.rotate i := by
  rfl
theorem bl945 {m:ℕ} (n:ℕ) (x:FreeGroup (Fin m)) :
    x ∈ rankRels n 1 ↔ ∃ a:FreeGroup (Fin m),a.toWord.length = 1 ∧ x = a ^ n := by
  rfl
theorem bl946 {m:ℕ} (n:ℕ) (x:FreeGroup (Fin m)) :
    x ∈ rankRels n 2 ↔ ∃ a:FreeGroup (Fin m),IsPrimitive a ∧ 1 < a.toWord.length ∧
      x = a ^ n ∧ Ar10 n 1 x ∧
      ∀ b:FreeGroup (Fin m),FreeGroup.IsCyclicallyReduced b.toWord → b ≠ 1 →
        ¬Ar9 b a := by
  rfl
theorem bl944 {m:ℕ} (n r:ℕ) (hn:0 < n) (hr:3 ≤ r)
    (x:FreeGroup (Fin m)) :
    x ∈ rankRels n r ↔ ∃ a:FreeGroup (Fin m),IsPrimitive a ∧ x = a ^ n ∧
      Ar10 n (r - 1) x ∧
      ∀ b:FreeGroup (Fin m),IsPrimitive b → FreeGroup.IsCyclicallyReduced b.toWord →
        Ar9 b a → b ^ n ∈ (⋃ i ≤ r - 1,rankRels n i) := by
  have _ := hn
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hr
  change x ∈ StageRaw.nextRelators n (k + 3) (StageRaw.stage n (k + 2)) m ↔ _
  simp only [StageRaw.nextRelators,if_neg (by omega:k + 3 ≠ 2),show k + 3 - 1 = k + 2 by omega,
    Ar10,if_neg (by omega:k + 2 ≠ 0),Set.mem_ofPred_eq,Ar9,rankRels,← StageRaw.history_eq]
theorem Ar10.cyclicallyReduced {m n r:ℕ} {a:FreeGroup (Fin m)}
    (ha:Ar10 n r a):FreeGroup.IsCyclicallyReduced a.toWord := by
  by_cases hr:r = 0
  · subst r
    exact (bl848 n a).mp ha
  · exact ((bl847 n r (by omega) a).mp ha).1
theorem Ar10.ne_one {m n r:ℕ} {a:FreeGroup (Fin m)}
    (ha:Ar10 n r a) (hr:0 < r):a ≠ 1 := by
  obtain ⟨_,_,b,k,hb,hk,hpow,_⟩ := (bl847 n r hr a).mp ha
  intro Zix
  rw [Zix] at hpow
  rcases pow_eq_one_iff.mp hpow.symm with hb1 | hk0
  · exact hb.ne_one hb1
  · omega
theorem Ar10.pow_not_mem_earlier {m n r:ℕ}
    {a:FreeGroup (Fin m)} (hcan:Ar10 n r (a ^ n))
    (ha:IsPrimitive a) (hr:0 < r) (hn:0 < n) :
    a ^ n ∉ (⋃ i ≤ r,rankRels n i) := by
  obtain ⟨_,_,b,k,hb,hk,hpow,hnot⟩ :=
    (bl847 n r hr (a ^ n)).mp hcan
  have hab:a = b := ha.eq_of_pow_eq_pow hb hn hk hpow
  rw [hab]
  exact hnot
theorem bl1776 {m:ℕ} (n r:ℕ) (hn:0 < n) (hr:0 < r)
    (x:FreeGroup (Fin m)) (hx:x ∈ rankRels n r) :
    x ∉ (⋃ i ≤ r - 1,rankRels n i) := by
  by_cases hr₁:r = 1
  · subst r
    obtain ⟨a,hlen,hpow⟩ := (bl945 n x).mp hx
    intro zbZ
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp zbZ
    obtain ⟨hir,hxi⟩ := Set.mem_iUnion.mp hi
    have hi0:i = 0 := by omega
    subst i
    rw [relators_zero,Set.mem_singleton_iff] at hxi
    have ZwO:a ^ n = 1 := hpow.symm.trans hxi
    rcases pow_eq_one_iff.mp ZwO with ha1 | hn0
    · exact (bl866 a hlen).ne_one ha1
    · omega
  by_cases hr₂:r = 2
  · subst r
    obtain ⟨a,ha,_,hpow,hcan,_⟩ := (bl946 n x).mp hx
    rw [hpow] at hcan
    rw [hpow]
    exact hcan.pow_not_mem_earlier ha (by omega) hn
  · obtain ⟨a,ha,hpow,hcan,_⟩ := (bl944 n r hn (by omega) x).mp hx
    rw [hpow] at hcan
    rw [hpow]
    exact hcan.pow_not_mem_earlier ha (by omega) hn
theorem bl1781 {m:ℕ} (n:ℕ) (hn:0 < n) (i r:ℕ) (hir:i < r) :
    Disjoint (rankRels (m := m) n i) (rankRels n r) := by
  apply Set.disjoint_left.mpr
  intro x hxi hxr
  exact bl1776 n r hn (by omega) x hxr
    (Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨by omega,hxi⟩⟩)
theorem bl1141 {m:ℕ} (n r:ℕ) (hn:0 < n) (hr:3 ≤ r)
    (a:FreeGroup (Fin m)) :
    a ^ n ∈ rankRels n r ↔ IsPrimitive a ∧ Ar10 n (r - 1) (a ^ n) ∧
      ∀ b:FreeGroup (Fin m),IsPrimitive b → FreeGroup.IsCyclicallyReduced b.toWord →
        Ar9 b a → b ^ n ∈ (⋃ i ≤ r - 1,rankRels n i) := by
  constructor
  · intro hrel
    obtain ⟨b,hb,hpow,hcan,tP⟩ := (bl944 n r hn hr (a ^ n)).mp hrel
    have hab:a = b := pow_left_injective (by omega:n ≠ 0) hpow
    subst b
    exact ⟨hb,hcan,tP⟩
  · rintro ⟨ha,hcan,tP⟩
    exact (bl944 n r hn hr (a ^ n)).mpr ⟨a,ha,rfl,hcan,tP⟩
theorem bl1775 {m:ℕ} (n r:ℕ) (hn:0 < n) (hr:0 < r)
    (x:FreeGroup (Fin m)) (hx:x ∈ rankRels n r) :
    ∃ a:FreeGroup (Fin m),IsPrimitive a ∧ FreeGroup.IsCyclicallyReduced a.toWord ∧ x = a ^ n := by
  by_cases hr₁:r = 1
  · subst r
    obtain ⟨a,hlen,hpow⟩ := (bl945 n x).mp hx
    have hcyc:FreeGroup.IsCyclicallyReduced a.toWord := by
      obtain ⟨c,hc⟩ := List.length_eq_one_iff.mp hlen
      rw [hc]
      exact FreeGroup.IsCyclicallyReduced.singleton
    exact ⟨a,bl866 a hlen,hcyc,hpow⟩
  by_cases hr₂:r = 2
  · subst r
    obtain ⟨a,ha,_,hpow,hcan,_⟩ := (bl946 n x).mp hx
    have hcyc := hcan.cyclicallyReduced
    rw [hpow] at hcyc
    exact ⟨a,ha,bl189 a n (by omega) hcyc,hpow⟩
  · obtain ⟨a,ha,hpow,hcan,_⟩ := (bl944 n r hn (by omega) x).mp hx
    have hcyc := hcan.cyclicallyReduced
    rw [hpow] at hcyc
    exact ⟨a,ha,bl189 a n (by omega) hcyc,hpow⟩
theorem bl1803 {m:ℕ} (n r:ℕ) (hn:0 < n) (hr:0 < r)
    (a:FreeGroup (Fin m)) (ha:a ^ n ∈ rankRels n r) :
    IsPrimitive a ∧ FreeGroup.IsCyclicallyReduced a.toWord := by
  obtain ⟨b,hb,hcyc,hpow⟩ := bl1775 n r hn hr (a ^ n) ha
  have hab:a = b := pow_left_injective (by omega:n ≠ 0) hpow
  subst b
  exact ⟨hb,hcyc⟩
theorem bl1005 {m:ℕ} (n r:ℕ)
    (hn:0 < n) (hr:0 < r) (x y:FreeGroup (Fin m))
    (hx:x ^ n ∈ rankRels n r) (hy:y ^ n ∈ rankRels n r) :
    ¬Ar9 x y := by
  obtain ⟨zSK,zp0⟩ := bl1803 n r hn hr x hx
  by_cases hr₁:r = 1
  · subst r
    obtain ⟨a,zlO,z58⟩ := (bl945 n (x ^ n)).mp hx
    obtain ⟨b,j9,ZHS⟩ := (bl945 n (y ^ n)).mp hy
    have hxa:x = a := pow_left_injective (by omega:n ≠ 0) z58
    have hyb:y = b := pow_left_injective (by omega:n ≠ 0) ZHS
    intro hsub
    obtain ⟨i,hi⟩ := (bl840 x y).mp hsub
    have hlen := hi.length_le
    simp only [List.length_flatten,List.map_replicate,List.sum_replicate,
      nsmul_eq_mul,Nat.cast_id,List.length_rotate,hxa,hyb,zlO,j9] at hlen
    omega
  by_cases hr₂:r = 2
  · subst r
    obtain ⟨a,_,_,hpow,_,tP⟩ := (bl946 n (y ^ n)).mp hy
    have hya:y = a := pow_left_injective (by omega:n ≠ 0) hpow
    rw [hya]
    exact tP x zp0 zSK.ne_one
  · intro hsub
    have tP := ((bl1141 n r hn (by omega) y).mp hy).2.2
    exact bl1776 n r hn hr (x ^ n) hx
      (tP x zSK zp0 hsub)
theorem bl1784 {m:ℕ} (n r:ℕ)
    (hn:15 ≤ n) (hr:0 < r) (x y:FreeGroup (Fin m))
    (hx:x ^ n ∈ rankRels n r) (hy:y ^ n ∈ rankRels n r)
    (hxy:x ≠ y) (z8q:x.toWord.length ≤ y.toWord.length)
    (c:List (Fin m × Bool)) (hcx:c <+: (x ^ n).toWord) (hcy:c <+: (y ^ n).toWord) :
    c.length < min (16 * x.toWord.length) (2 * y.toWord.length) := by
  obtain ⟨zSK,zp0⟩ := bl1803 n r (by omega) hr x hx
  obtain ⟨z0Q,zxJ⟩ := bl1803 n r (by omega) hr y hy
  apply bl1846 x y zSK z0Q zp0 zxJ hxy z8q ?_ n hn c hcx hcy
  intro hsub
  exact bl1005 n r (by omega) hr x y hx hy
    ((bl840 x y).mpr ⟨0,by simpa only [List.rotate_zero] using hsub⟩)
end ART
namespace ART
private def IsCubeFree {α:Type*}:List α → Prop := fun w =>
    ∀ B:List α,B ≠ [] → ¬(List.replicate 3 B).flatten <:+: w
theorem isCubeFree_iff {α:Type*} (w:List α) :
    IsCubeFree w ↔ ∀ B:List α,B ≠ [] → ¬(List.replicate 3 B).flatten <:+: w := by
  rfl
theorem IsCubeFree.map {α β:Type*} {w:List α} (hw:IsCubeFree w)
    {f:α → β} (hf:Function.Injective f):IsCubeFree (w.map f) := by
  apply (isCubeFree_iff (w.map f)).mpr
  intro B hB zxK
  obtain ⟨T,hT,hmap⟩ := List.infix_map_iff.mp zxK
  let C := T.take B.length
  have ZwP:C.map f = B := by
    change (T.take B.length).map f = B
    rw [List.map_take,← hmap]
    simp only [List.replicate_succ,List.replicate_zero,List.flatten_cons,
      List.flatten_nil,List.append_nil]
    exact List.take_left
  have hCne:C ≠ [] := by
    intro hnil
    rw [hnil,List.map_nil] at ZwP
    exact hB ZwP.symm
  have ZCC:T = (List.replicate 3 C).flatten := by
    apply List.map_injective_iff.mpr hf
    rw [← hmap,List.map_flatten,List.map_replicate,ZwP]
  exact (isCubeFree_iff w).mp hw C hCne (ZCC ▸ hT)
theorem IsCubeFree.nil {α:Type*}:IsCubeFree ([]:List α) := by
  apply (isCubeFree_iff []).mpr
  intro B hB hsub
  have hpos := List.length_pos_iff.mpr hB
  have hlen := hsub.length_le
  simp only [List.replicate_succ,List.replicate_zero,List.flatten_cons,
    List.flatten_nil,List.length_append,List.length_nil] at hlen
  omega
theorem IsCubeFree.singleton {α:Type*} (a:α):IsCubeFree [a] := by
  apply (isCubeFree_iff [a]).mpr
  intro B hB hsub
  have hpos := List.length_pos_iff.mpr hB
  have hlen := hsub.length_le
  simp only [List.replicate_succ,List.replicate_zero,List.flatten_cons,
    List.flatten_nil,List.length_append,List.length_cons,List.length_nil] at hlen
  omega
end ART
namespace ART
private noncomputable abbrev Ar108 {m:ℕ} (n r:ℕ) :
    FreeGroup (Fin m) → FreeGroup (Fin m) :=
  (StageRaw.stage n r).normal m
private noncomputable def canonicalForm {m:ℕ} (n:ℕ) (x:FreeGroup (Fin m)):FreeGroup (Fin m) :=
  Classical.epsilon (fun y => ∃ s:ℕ,∀ i,s ≤ i → Ar108 n i x = y)
theorem bl1235 {m:ℕ} (n:ℕ) (x:FreeGroup (Fin m)) :
    Ar108 n 0 x = x := by
  rfl
private def Ar5 {m:ℕ} (n r:ℕ) (q:ℚ) :
    FreeGroup (Fin m) → Prop := fun x =>
    ∃ a:FreeGroup (Fin m),IsPrimitive a ∧
      FreeGroup.IsCyclicallyReduced a.toWord ∧ a ^ n ∈ rankRels n r ∧
      ∃ k:ℕ,∃ u:List (Fin m × Bool),
        u <:+: (List.replicate k a.toWord).flatten ∧ u <:+: x.toWord ∧
          q * (a.toWord.length:ℚ) < (u.length:ℚ)
theorem bl786 {m:ℕ} (n r:ℕ) (q:ℚ) (x:FreeGroup (Fin m)) :
    Ar5 n r q x ↔ ∃ a:FreeGroup (Fin m),IsPrimitive a ∧
      FreeGroup.IsCyclicallyReduced a.toWord ∧ a ^ n ∈ rankRels n r ∧
      ∃ k:ℕ,∃ u:List (Fin m × Bool),
        u <:+: (List.replicate k a.toWord).flatten ∧ u <:+: x.toWord ∧
          q * (a.toWord.length:ℚ) < (u.length:ℚ) := by
  rfl
theorem Ar5.mono_threshold {m n r:ℕ} {p q:ℚ}
    (hpq:p ≤ q) {x:FreeGroup (Fin m)} (hx:Ar5 n r q x) :
    Ar5 n r p x := by
  obtain ⟨a,ha,hcyc,hrel,k,u,ZA,ZH,hlen⟩ :=
    (bl786 n r q x).mp hx
  refine (bl786 n r p x).mpr
    ⟨a,ha,hcyc,hrel,k,u,ZA,ZH,?_⟩
  exact (mul_le_mul_of_nonneg_right hpq (Nat.cast_nonneg _)).trans_lt hlen
private abbrev Ar12 {m:ℕ} (n r exponent:ℕ) :
    FreeGroup (Fin m) → Prop := StageRaw.free n ((StageRaw.stage n r).history m) exponent
theorem bl854 {m:ℕ} (n r exponent:ℕ) (x:FreeGroup (Fin m)) :
    Ar12 n r exponent x ↔ ∀ a:FreeGroup (Fin m),IsPrimitive a →
      a ^ n ∉ (⋃ i ≤ r,rankRels n i) →
      ¬(List.replicate exponent a.toWord).flatten <:+: x.toWord := by
  simp only [Ar12,StageRaw.free,rankRels,← StageRaw.history_eq]
theorem bl859 {m:ℕ} (n r exponent:ℕ) (he:0 < exponent) :
    Ar12 (m := m) n r exponent 1 := by
  apply (bl854 n r exponent 1).mpr
  intro a ha _ hsub
  have hlen := hsub.length_le
  simp only [FreeGroup.toWord_one,List.length_nil,List.length_flatten,
    List.map_replicate,List.sum_replicate,nsmul_eq_mul,Nat.cast_id] at hlen
  have jv:0 < a.toWord.length := List.length_pos_iff.mpr
    (fun h => ha.ne_one (FreeGroup.toWord_eq_nil_iff.mp h))
  have hpos := Nat.mul_pos he jv
  omega
private abbrev Ar7 {m:ℕ} (n r:ℕ) :
    FreeGroup (Fin m) → FreeGroup (Fin m) → FreeGroup (Fin m) → Prop := fun d₁ d₂ d₃ =>
  Ar12 n r 15 d₁ ∧ Ar12 n r 15 d₂ ∧
    Ar12 n r 15 d₃ ∧
    d₁ * d₂ * d₃⁻¹ ∈ Subgroup.normalClosure ((StageRaw.stage n r).history m)
theorem bl832 {m:ℕ} (n r:ℕ) (d₁ d₂ d₃:FreeGroup (Fin m)) :
    Ar7 n r d₁ d₂ d₃ ↔
      Ar12 n r 15 d₁ ∧ Ar12 n r 15 d₂ ∧
      Ar12 n r 15 d₃ ∧
      d₁ * d₂ * d₃⁻¹ ∈ Subgroup.normalClosure (⋃ i ≤ r,rankRels n i) := by
  simp only [Ar7,rankRels,← StageRaw.history_eq]
theorem Ar7.free {m n r:ℕ} {d₁ d₂ d₃:FreeGroup (Fin m)}
    (h:Ar7 n r d₁ d₂ d₃) :
    Ar12 n r 15 d₁ ∧ Ar12 n r 15 d₂ ∧
      Ar12 n r 15 d₃ := by
  obtain ⟨h₁,h₂,h₃,_⟩ := (bl832 n r d₁ d₂ d₃).mp h
  exact ⟨h₁,h₂,h₃⟩
theorem Ar12.mono_rank {m n r s exponent:ℕ} {x:FreeGroup (Fin m)}
    (hx:Ar12 n r exponent x) (hrs:r ≤ s) :
    Ar12 n s exponent x := by
  apply (bl854 n s exponent x).mpr
  intro a ha hnot
  apply (bl854 n r exponent x).mp hx a ha
  intro zbZ
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp zbZ
  obtain ⟨hir,hai⟩ := Set.mem_iUnion.mp hi
  exact hnot (Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨hir.trans hrs,hai⟩⟩)
private def Ar85 {m:ℕ} (n r:ℕ)
    (A B p q X d₁ d₂ d₃:FreeGroup (Fin m)):Prop := Ar7 n r d₁ d₂ d₃ ∧
      A.toWord = p.toWord ++ d₁.toWord ++ X.toWord ∧
      B.toWord = X⁻¹.toWord ++ d₂.toWord ++ q.toWord ∧
      FreeGroup.IsReduced (p.toWord ++ d₁.toWord ++ d₂.toWord ++ q.toWord) ∧
      (Ar108 n r (A * B)).toWord = p.toWord ++ d₃.toWord ++ q.toWord
theorem bl1877 {m:ℕ} (n r:ℕ)
    (A B p q X d₁ d₂ d₃:FreeGroup (Fin m)) :
    Ar85 n r A B p q X d₁ d₂ d₃ ↔
      Ar7 n r d₁ d₂ d₃ ∧
      A.toWord = p.toWord ++ d₁.toWord ++ X.toWord ∧
      B.toWord = X⁻¹.toWord ++ d₂.toWord ++ q.toWord ∧
      FreeGroup.IsReduced (p.toWord ++ d₁.toWord ++ d₂.toWord ++ q.toWord) ∧
      (Ar108 n r (A * B)).toWord = p.toWord ++ d₃.toWord ++ q.toWord := by
  rfl
theorem Ar85.left {m n r:ℕ}
    {A B p q X d₁ d₂ d₃:FreeGroup (Fin m)}
    (h:Ar85 n r A B p q X d₁ d₂ d₃):A = p * d₁ * X := by
  have hw := ((bl1877 n r A B p q X d₁ d₂ d₃).mp h).2.1
  have hg := congrArg FreeGroup.mk hw
  simpa only [← FreeGroup.mul_mk,FreeGroup.mk_toWord,mul_assoc] using hg
theorem Ar85.right {m n r:ℕ}
    {A B p q X d₁ d₂ d₃:FreeGroup (Fin m)}
    (h:Ar85 n r A B p q X d₁ d₂ d₃):B = X⁻¹ * d₂ * q := by
  have hw := ((bl1877 n r A B p q X d₁ d₂ d₃).mp h).2.2.1
  have hg := congrArg FreeGroup.mk hw
  simpa only [← FreeGroup.mul_mk,FreeGroup.mk_toWord,mul_assoc] using hg
theorem Ar85.product {m n r:ℕ}
    {A B p q X d₁ d₂ d₃:FreeGroup (Fin m)}
    (h:Ar85 n r A B p q X d₁ d₂ d₃) :
    Ar108 n r (A * B) = p * d₃ * q := by
  have hw := ((bl1877 n r A B p q X d₁ d₂ d₃).mp h).2.2.2.2
  have hg := congrArg FreeGroup.mk hw
  simpa only [← FreeGroup.mul_mk,FreeGroup.mk_toWord,mul_assoc] using hg
theorem Ar85.square_cancellation {m n r:ℕ}
    {A p q X d₁ d₂ d₃:FreeGroup (Fin m)}
    (h:Ar85 n r A A p q X d₁ d₂ d₃) :
    X.toWord = FreeGroup.invRev (FreeGroup.reduceCyclically.conjugator A.toWord) := by
  obtain ⟨_,ZQ,ZK,hred,_⟩ := (bl1877 n r A A p q X d₁ d₂ d₃).mp h
  let P := FreeGroup.reduceCyclically.conjugator A.toWord
  let W := FreeGroup.reduceCyclically A.toWord
  have zbb:A * A = p * d₁ * d₂ * q := by
    calc
      _ = (p * d₁ * X) * (X⁻¹ * d₂ * q) := congrArg₂ (· * ·) h.left h.right
      _ = _ := by simp only [mul_assoc,mul_inv_cancel_left]
  have hmk:FreeGroup.mk (p.toWord ++ d₁.toWord ++ d₂.toWord ++ q.toWord) =
      p * d₁ * d₂ * q := by
    simp only [← FreeGroup.mul_mk,FreeGroup.mk_toWord]
  have ZoO:(A * A).toWord = p.toWord ++ d₁.toWord ++ d₂.toWord ++ q.toWord := by
    rw [zbb,← hmk,FreeGroup.toWord_mk,hred.reduce_eq]
  have hword₂:(A * A).toWord = P ++ (W ++ W) ++ FreeGroup.invRev P := by
    rw [← pow_two A,FreeGroup.toWord_pow,
      FreeGroup.reduceCyclically.reduce_flatten_replicate FreeGroup.isReduced_toWord 2,
      if_neg (by omega:(2:ℕ) ≠ 0)]
    simp only [P,W,List.replicate_succ,List.replicate_zero,List.flatten_cons,
      List.flatten_nil,List.append_nil]
  have z8r:P ++ W ++ FreeGroup.invRev P = A.toWord :=
    FreeGroup.reduceCyclically.conj_conjugator_reduceCyclically A.toWord
  have ZoP := congrArg List.length ZQ
  have zMZ := congrArg List.length ZK
  have ZwQ := congrArg List.length ZoO
  have ZwR := congrArg List.length hword₂
  have ZHT := congrArg List.length z8r
  simp only [List.length_append,FreeGroup.toWord_inv,FreeGroup.invRev_length] at ZoP zMZ ZwQ ZwR ZHT
  have ZCD:X.toWord.length = P.length := by omega
  have Zsn:X.toWord <:+ A.toWord := ⟨p.toWord ++ d₁.toWord,ZQ.symm⟩
  have ZHU:FreeGroup.invRev P <:+ A.toWord := ⟨P ++ W,z8r⟩
  have ZCE:X.toWord <:+ FreeGroup.invRev P :=
    List.suffix_of_suffix_length_le Zsn ZHU (by rw [FreeGroup.invRev_length]; exact ZCD.le)
  exact ZCE.eq_of_length (by rw [FreeGroup.invRev_length]; exact ZCD)
theorem Ar85.square_body_decompositions {m n r:ℕ}
    {A p q X d₁ d₂ d₃:FreeGroup (Fin m)}
    (h:Ar85 n r A A p q X d₁ d₂ d₃) :
    p.toWord ++ d₁.toWord = FreeGroup.reduceCyclically.conjugator A.toWord ++
        FreeGroup.reduceCyclically A.toWord ∧
      d₂.toWord ++ q.toWord = FreeGroup.reduceCyclically A.toWord ++
        FreeGroup.invRev (FreeGroup.reduceCyclically.conjugator A.toWord) := by
  obtain ⟨_,ZQ,ZK,_,_⟩ := (bl1877 n r A A p q X d₁ d₂ d₃).mp h
  have Q8 := FreeGroup.reduceCyclically.conj_conjugator_reduceCyclically A.toWord
  constructor
  · apply List.append_cancel_right (bs :=
      FreeGroup.invRev (FreeGroup.reduceCyclically.conjugator A.toWord))
    rw [← h.square_cancellation]
    exact ZQ.symm.trans (by simpa only [h.square_cancellation] using Q8.symm)
  · apply List.append_cancel_left (as := FreeGroup.reduceCyclically.conjugator A.toWord)
    rw [FreeGroup.toWord_inv,h.square_cancellation,FreeGroup.invRev_invRev] at ZK
    simpa only [List.append_assoc] using ZK.symm.trans Q8.symm
theorem bl706 (m n:ℕ) (A B:FreeGroup (Fin m)) :
    ∃ p q X:FreeGroup (Fin m),Ar85 n 0 A B p q X 1 1 1 := by
  obtain ⟨P,Q,X,hA,hB,hred⟩ := bl639 A.toWord B.toWord
    FreeGroup.isReduced_toWord FreeGroup.isReduced_toWord
  have ZCF:FreeGroup.IsReduced (P ++ X) := by rw [← hA]; exact FreeGroup.isReduced_toWord
  have ZHV:FreeGroup.IsReduced (FreeGroup.invRev X ++ Q) := by
    rw [← hB]; exact FreeGroup.isReduced_toWord
  have Y0:(FreeGroup.mk P).toWord = P := by
    rw [FreeGroup.toWord_mk,FreeGroup.IsReduced.reduce_eq ZCF.left_of_append]
  have zc8:(FreeGroup.mk Q).toWord = Q := by
    rw [FreeGroup.toWord_mk,FreeGroup.IsReduced.reduce_eq ZHV.right_of_append]
  have zqC:(FreeGroup.mk X).toWord = X := by
    rw [FreeGroup.toWord_mk,FreeGroup.IsReduced.reduce_eq ZCF.right_of_append]
  have zhf:A = FreeGroup.mk P * FreeGroup.mk X := by
    simpa only [← FreeGroup.mul_mk,FreeGroup.mk_toWord] using congrArg FreeGroup.mk hA
  have ziE:B = (FreeGroup.mk X)⁻¹ * FreeGroup.mk Q := by
    simpa only [← FreeGroup.mul_mk,← FreeGroup.inv_mk,FreeGroup.mk_toWord] using congrArg FreeGroup.mk hB
  have za2:A * B = FreeGroup.mk (P ++ Q) := by
    rw [zhf,ziE]
    rw [mul_assoc,mul_inv_cancel_left,FreeGroup.mul_mk]
  have htri:Ar7 (m := m) n 0 1 1 1 := by
    apply (bl832 n 0 1 1 1).mpr
    refine ⟨bl859 n 0 15 (by omega),
      bl859 n 0 15 (by omega),
      bl859 n 0 15 (by omega),?_⟩
    simp only [one_mul,inv_one]
    exact Subgroup.one_mem _
  refine ⟨FreeGroup.mk P,FreeGroup.mk Q,FreeGroup.mk X,
    (bl1877 n 0 A B _ _ _ 1 1 1).mpr ⟨htri,?_,?_,?_,?_⟩⟩
  · simpa only [Y0,zqC,FreeGroup.toWord_one,List.append_nil] using hA
  · simpa only [zc8,FreeGroup.toWord_inv,zqC,FreeGroup.toWord_one,List.append_nil] using hB
  · simpa only [Y0,zc8,FreeGroup.toWord_one,List.append_nil] using hred
  · rw [bl1235,za2,FreeGroup.toWord_mk,hred.reduce_eq,
      Y0,zc8,FreeGroup.toWord_one,List.append_nil]
end ART
namespace ART
private structure Ar38 (m n r:ℕ)
    (zC:ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)):Prop where
  pf_image:canonicalWords (m := m) n r = Set.range (Ar108 n r)
  pf_nested:0 < r → canonicalWords (m := m) n r ⊆ canonicalWords n (r - 1)
  pf_rel_inv:∀ x ∈ rankRels (m := m) n r,x⁻¹ ∈ rankRels n r
  pf_rel_rotate:∀ x ∈ rankRels (m := m) n r,∀ k,
    FreeGroup.mk (x.toWord.rotate k) ∈ rankRels n r
  pf_rel_disjoint:∀ i < r,Disjoint (rankRels (m := m) n i) (rankRels n r)
  pf_rel_zero:r = 0 → rankRels (m := m) n r = {1}
  pf_rel_power:0 < r → ∀ x ∈ rankRels (m := m) n r,
    ∃ a,IsPrimitive a ∧ FreeGroup.IsCyclicallyReduced a.toWord ∧ x = a ^ n
  pf_immediate:0 < r → ∀ x ∈ canonicalWords (m := m) n (r - 1),
    ¬Ar5 n r ((n:ℚ) / 2 - 5 * 15 - 2) x → x ∈ canonicalWords n r
  pf_smallCancellation:∀ i,1 ≤ i → i ≤ r → ∀ x y:FreeGroup (Fin m),
    x ^ n ∈ rankRels n i → y ^ n ∈ rankRels n r →
    ∀ c:List (Fin m × Bool),c <+: (x ^ n).toWord → c <+: (y ^ n).toWord →
    (i < r → c.length < 2 * y.toWord.length) ∧
    (i = r → x ≠ y → x.toWord.length ≤ y.toWord.length →
      c.length < min (16 * x.toWord.length) (2 * y.toWord.length))
  pf_fixed:∀ x ∈ canonicalWords (m := m) n r,Ar108 n r x = x
  pf_inv:∀ x:FreeGroup (Fin m),
    Ar108 n r x⁻¹ = (Ar108 n r x)⁻¹
  pf_classify:∀ x y:FreeGroup (Fin m),
    Ar108 n r x = Ar108 n r y ↔
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r,rankRels n i)) x =
        QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r,rankRels n i)) y
  pf_subword_ne_one:∀ A ∈ canonicalWords (m := m) n r,∀ b:FreeGroup (Fin m),
    b ≠ 1 → b.toWord <:+: A.toWord →
    b ∉ Subgroup.normalClosure (⋃ i ≤ r,rankRels n i)
  pf_triangle:∀ A ∈ canonicalWords (m := m) n r,∀ B ∈ canonicalWords n r,
    let (p,q,X,d₁,d₂,d₃) := zC r A B
    Ar85 n r A B p q X d₁ d₂ d₃ ∧
      (0 < r →
        let (p₀,q₀,X₀,e₁,e₂,e₃) := zC (r - 1) A B
        X = X₀ ∧ p.toWord <+: p₀.toWord ∧ q.toWord <:+ q₀.toWord ∧
          (d₁ = e₁ → d₂ = e₂ → d₃ = e₃))
  pf_triangle_zero:r = 0 → ∀ A B:FreeGroup (Fin m),
    let (_,_,_,d₁,d₂,d₃) := zC r A B
    d₁ = 1 ∧ d₂ = 1 ∧ d₃ = 1
  pf_extend:∀ a:FreeGroup (Fin m),IsPrimitive a →
    a ^ n ∉ (⋃ i ≤ r,rankRels n i) →
    ∀ L₁ R₁ L₂ R₂:FreeGroup (Fin m),
      FreeGroup.IsReduced
        (L₁.toWord ++ (List.replicate 15 a.toWord).flatten ++ R₁.toWord) →
      FreeGroup.IsReduced
        (L₂.toWord ++ (List.replicate 15 a.toWord).flatten ++ R₂.toWord) →
      L₁ * a ^ 15 * R₁ ∈ canonicalWords n r →
      L₂ * a ^ 15 * R₂ ∈ canonicalWords n r →
      ∀ N,15 ≤ N → L₁ * a ^ N * R₂ ∈ canonicalWords n r ∧
        FreeGroup.IsReduced
          (L₁.toWord ++ (List.replicate N a.toWord).flatten ++ R₂.toWord)
  pf_prefix_triangle:∀ A ∈ canonicalWords (m := m) n r,∀ a:FreeGroup (Fin m),
    a.toWord <+: A.toWord → ∃ p d₁ d₃:FreeGroup (Fin m),
      Ar7 n r d₁ 1 d₃ ∧
      a.toWord = p.toWord ++ d₁.toWord ∧
      (Ar108 n r a).toWord = p.toWord ++ d₃.toWord
theorem Ar38.image:type_of% @Ar38.pf_image := @Ar38.pf_image
theorem Ar38.nested:type_of% @Ar38.pf_nested := @Ar38.pf_nested
theorem Ar38.rel_inv:type_of% @Ar38.pf_rel_inv := @Ar38.pf_rel_inv
theorem Ar38.rel_rotate:type_of% @Ar38.pf_rel_rotate := @Ar38.pf_rel_rotate
theorem Ar38.rel_disjoint:type_of% @Ar38.pf_rel_disjoint := @Ar38.pf_rel_disjoint
theorem Ar38.rel_zero:type_of% @Ar38.pf_rel_zero := @Ar38.pf_rel_zero
theorem Ar38.rel_power:type_of% @Ar38.pf_rel_power := @Ar38.pf_rel_power
theorem Ar38.immediate:type_of% @Ar38.pf_immediate := @Ar38.pf_immediate
theorem Ar38.smallCancellation:type_of% @Ar38.pf_smallCancellation := @Ar38.pf_smallCancellation
theorem Ar38.fixed:type_of% @Ar38.pf_fixed := @Ar38.pf_fixed
theorem Ar38.inv:type_of% @Ar38.pf_inv := @Ar38.pf_inv
theorem Ar38.classify:type_of% @Ar38.pf_classify := @Ar38.pf_classify
theorem Ar38.subword_ne_one:type_of% @Ar38.pf_subword_ne_one := @Ar38.pf_subword_ne_one
theorem Ar38.triangle:type_of% @Ar38.pf_triangle := @Ar38.pf_triangle
theorem Ar38.triangle_zero:type_of% @Ar38.pf_triangle_zero := @Ar38.pf_triangle_zero
theorem Ar38.extend:type_of% @Ar38.pf_extend := @Ar38.pf_extend
theorem Ar38.prefix_triangle:type_of% @Ar38.pf_prefix_triangle := @Ar38.pf_prefix_triangle
theorem Ar38.build:type_of% @Ar38.mk := @Ar38.mk
private structure RankHypotheses (m n r:ℕ)
    (zC:ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)):Prop extends
      Ar38 m n r zC where
  pf_powers:∀ a:FreeGroup (Fin m),
    a ^ n ∉ Subgroup.normalClosure (⋃ i ≤ r,rankRels n i) →
    ∃ K M₀:ℕ,∃ W Z b:FreeGroup (Fin m),
      (∀ M,M₀ ≤ M → (Ar108 n r (a ^ M)).toWord =
        W.toWord ++ (List.replicate (M - K) b.toWord).flatten ++ Z.toWord) ∧
      IsConj (QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r,rankRels n i)) a)
        (QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r,rankRels n i)) b)
theorem RankHypotheses.asAr38:type_of% @RankHypotheses.toAr38 := @RankHypotheses.toAr38
theorem RankHypotheses.powers:type_of% @RankHypotheses.pf_powers := @RankHypotheses.pf_powers
theorem RankHypotheses.build:type_of% @RankHypotheses.mk := @RankHypotheses.mk
theorem RankHypotheses.congr_upto {m n r:ℕ}
    {f g:ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hfg:∀ i,i ≤ r → f i = g i) (h:RankHypotheses m n r f) :
    RankHypotheses m n r g := by
  refine { toAr38 := {
    pf_image := h.image,pf_nested := h.nested,pf_rel_inv := h.rel_inv,pf_rel_rotate := h.rel_rotate,
    pf_rel_disjoint := h.rel_disjoint,pf_rel_zero := h.rel_zero,pf_rel_power := h.rel_power,
    pf_immediate := h.immediate,pf_smallCancellation := h.smallCancellation,pf_fixed := h.fixed,
    pf_inv := h.inv,pf_classify := h.classify,pf_subword_ne_one := h.subword_ne_one,
    pf_triangle := ?_,pf_triangle_zero := ?_,pf_extend := h.extend,
    pf_prefix_triangle := h.prefix_triangle },pf_powers := h.powers }
  · intro A hA B hB
    simpa only [hfg r le_rfl,hfg (r - 1) (Nat.sub_le r 1)] using h.triangle A hA B hB
  · intro hr A B
    simpa only [hfg r le_rfl] using h.triangle_zero hr A B
private noncomputable def Ar114 {m:ℕ} (n:ℕ) :
    ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) :=
  Classical.epsilon (fun zC => ∀ r,RankHypotheses m n r zC)
theorem bl1814 (m n:ℕ)
    (hex:∃ zC,∀ r,RankHypotheses m n r zC) :
    ∀ r,RankHypotheses m n r (Ar114 n) := by
  exact Classical.epsilon_spec hex
theorem bl90 (m n:ℕ) (hm:2 ≤ m) (hn:Odd n)
    (zF:557 ≤ n) (x:FreeGroup (Fin m)) (s:ℕ)
    (hs:∀ i,s ≤ i → Ar108 n i x = Ar108 n s x) :
    canonicalForm n x = Ar108 n s x := by
  classical
  have _ := And.intro hm (And.intro hn zF)
  obtain ⟨t,ht⟩ := Classical.epsilon_spec
    (p := fun y => ∃ t:ℕ,∀ i,t ≤ i → Ar108 n i x = y) ⟨_,s,hs⟩
  exact (ht (max s t) (Nat.le_max_right s t)).symm.trans (hs _ (Nat.le_max_left s t))
theorem IsCubeFree.not_hasLargeRankPower {m:ℕ} (n r:ℕ) (q:ℚ) (hq:3 ≤ q)
    {x:FreeGroup (Fin m)} (hx:IsCubeFree x.toWord) :
    ¬Ar5 n r q x := by
  intro qG
  obtain ⟨a,ha,_,_,k,u,ZA,ZH,Qu⟩ :=
    (bl786 n r q x).mp qG
  have jv:0 < a.toWord.length := List.length_pos_iff.mpr
    (fun h => ha.ne_one (FreeGroup.toWord_eq_nil_iff.mp h))
  have zqJ:(3:ℚ) * (a.toWord.length:ℚ) < (u.length:ℚ) :=
    (mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg _)).trans_lt Qu
  have zn6:((3 * a.toWord.length:ℕ):ℚ) < (u.length:ℚ) := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using zqJ
  have hnat:3 * a.toWord.length ≤ u.length :=
    ((Nat.cast_lt (α := ℚ)).mp zn6).le
  obtain ⟨P,Q,hcut,hup⟩ := bl268 a.toWord u k ZA
  have zCs:(Q ++ P).length = a.toWord.length := by
    simp only [hcut,List.length_append,Nat.add_comm]
  have zDH:(List.replicate 3 (Q ++ P)).flatten <+: u := by
    apply List.prefix_of_prefix_length_le
      (bl756 (Q ++ P) (by omega:3 ≤ k + 1 + 3))
      (hup.trans (bl756 (Q ++ P) (by omega:k + 1 ≤ k + 1 + 3)))
    simpa only [List.length_flatten,List.map_replicate,List.sum_replicate,
      nsmul_eq_mul,Nat.cast_id,zCs] using hnat
  have ZCG:Q ++ P ≠ [] := by
    intro hnil
    have hlen := congrArg List.length hnil
    rw [zCs,List.length_nil] at hlen
    omega
  exact (isCubeFree_iff x.toWord).mp hx (Q ++ P) ZCG (zDH.isInfix.trans ZH)
theorem bl1245 {m n i j:ℕ} (hij:i ≤ j) :
    Subgroup.normalClosure (⋃ k ≤ i,rankRels (m := m) n k) ≤
      Subgroup.normalClosure (⋃ k ≤ j,rankRels n k) := by
  apply Subgroup.normalClosure_mono
  intro x hx
  obtain ⟨k,hk⟩ := Set.mem_iUnion.mp hx
  obtain ⟨hki,hxk⟩ := Set.mem_iUnion.mp hk
  exact Set.mem_iUnion.mpr ⟨k,Set.mem_iUnion.mpr ⟨hki.trans hij,hxk⟩⟩
end ART
namespace ART
theorem bl818 {α:Type*} (L:List (α × Bool)) (k:ℕ) :
    FreeGroup.invRev (List.replicate k L).flatten =
      (List.replicate k (FreeGroup.invRev L)).flatten := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ,List.flatten_cons,FreeGroup.invRev_append,ih]
    rw [List.replicate_succ',List.flatten_append,List.flatten_singleton]
theorem bl820 {α:Type*} {u w:List (α × Bool)} (h:u <+: w) :
    FreeGroup.invRev u <:+ FreeGroup.invRev w := by
  obtain ⟨v,hv⟩ := h
  exact ⟨FreeGroup.invRev v,by rw [← FreeGroup.invRev_append,hv]⟩
theorem bl821 {α:Type*} {u w:List (α × Bool)} (h:u <:+ w) :
    FreeGroup.invRev u <+: FreeGroup.invRev w := by
  obtain ⟨v,hv⟩ := h
  exact ⟨FreeGroup.invRev v,by rw [← FreeGroup.invRev_append,hv]⟩
theorem invRev_isInfix {α:Type*} {u w:List (α × Bool)} (h:u <:+: w) :
    FreeGroup.invRev u <:+: FreeGroup.invRev w := by
  obtain ⟨L,R,hLR⟩ := h
  refine ⟨FreeGroup.invRev R,FreeGroup.invRev L,?_⟩
  simpa only [FreeGroup.invRev_append,List.append_assoc] using congrArg FreeGroup.invRev hLR
end ART
namespace ART
theorem bl864 {α:Type*} (u v p d:List α)
    (h:u ++ v = p ++ d) (hno:¬v <:+: d):u <+: p := by
  have hp:p <+: u ++ v := ⟨d,h.symm⟩
  apply List.prefix_of_prefix_length_le (List.prefix_append u v) hp
  by_contra hlen
  have ZwS := congrArg List.length h
  simp only [List.length_append] at ZwS
  have zgl:v.length ≤ d.length := by omega
  have hd:d <:+ u ++ v := ⟨p,h.symm⟩
  exact hno (List.suffix_of_suffix_length_le (List.suffix_append u v) hd zgl).isInfix
theorem bl887 {α:Type*} (U v T P D q:List α)
    (h:U ++ v ++ T = P ++ D ++ q) (hP:P.length ≤ U.length)
    (hno:¬v <:+: D):T <:+ q := by
  have hq:q <:+ U ++ v ++ T := ⟨P ++ D,h.symm⟩
  have hT:T <:+ U ++ v ++ T := List.suffix_append _ _
  by_cases hlen:T.length ≤ q.length
  · exact List.suffix_of_suffix_length_le hT hq hlen
  · have Y0:P <+: U ++ v ++ T := ⟨D ++ q,by simpa only [List.append_assoc] using h.symm⟩
    have ziL:U <+: U ++ v ++ T := ⟨v ++ T,by simp only [List.append_assoc]⟩
    obtain ⟨L,hL⟩ := List.prefix_of_prefix_length_le Y0 ziL hP
    obtain ⟨R,hR⟩ := List.suffix_of_suffix_length_le hq hT (le_of_not_ge hlen)
    have heq:P ++ (L ++ v ++ R) ++ q = P ++ D ++ q := by
      simpa only [← hL,← hR,List.append_assoc] using h
    have hD:L ++ v ++ R = D :=
      List.append_cancel_left (List.append_cancel_right heq)
    exact False.elim (hno ⟨L,R,hD⟩)
end ART
namespace ART
theorem bl427 {α:Type*} (Inv:ℕ → (ℕ → α) → Prop)
    (Zis:∀ r f g,(∀ i,i ≤ r → f i = g i) → Inv r f → Inv r g)
    (Vh:∃ f:ℕ → α,Inv 0 f)
    (Ve:∀ r (f:ℕ → α),(∀ i,i ≤ r → Inv i f) →
      ∃ g:ℕ → α,(∀ i,i ≤ r → g i = f i) ∧ ∀ i,i ≤ r + 1 → Inv i g) :
    ∃ f:ℕ → α,∀ r,Inv r f := by
  classical
  have jD:∀ i,i ≤ 0 → Inv i (Classical.choose Vh) := by
    intro i hi
    have hi0:i = 0 := by omega
    subst i
    exact Classical.choose_spec Vh
  let first:{f:ℕ → α // ∀ i,i ≤ 0 → Inv i f} := ⟨Classical.choose Vh,jD⟩
  let next (r:ℕ) (f:{f:ℕ → α // ∀ i,i ≤ r → Inv i f}) :
      {g:ℕ → α // ∀ i,i ≤ r + 1 → Inv i g} :=
    ⟨Classical.choose (Ve r f.val f.property),
      (Classical.choose_spec (Ve r f.val f.property)).2⟩
  let stage:(r:ℕ) → {f:ℕ → α // ∀ i,i ≤ r → Inv i f} := Nat.rec first next
  have zXA (r i:ℕ) (hi:i ≤ r):(stage (r + 1)).val i = (stage r).val i :=
    (Classical.choose_spec (Ve r (stage r).val (stage r).property)).1 i hi
  have Jh:∀ r s,r ≤ s → ∀ i,i ≤ r → (stage s).val i = (stage r).val i := by
    intro r s hrs
    induction s,hrs using Nat.le_induction with
    | base => intro i _; rfl
    | succ s hrs ih =>
      intro i hi
      exact (zXA s i (hi.trans hrs)).trans (ih i hi)
  refine ⟨fun i => (stage i).val i,?_⟩
  intro r
  apply Zis r (stage r).val _ ?_ ((stage r).property r le_rfl)
  intro i hi
  exact Jh i r hi i le_rfl
theorem bl277 {α:Type*} (w:ℕ → List α)
    (hw:∀ i j,i ≤ j → w j <+: w i) :
    ∃ r,∀ i,r ≤ i → w i = w r := by
  have hlen:Antitone (fun i => (w i).length) := fun i j hij => (hw i j hij).length_le
  obtain ⟨r,hr⟩ := WellFoundedLT.antitone_chain_condition hlen
  exact ⟨r,fun i hi => (hw r i hi).eq_of_length (hr i hi).symm⟩
theorem bl278 {α:Type*} (w:ℕ → List α)
    (hw:∀ i j,i ≤ j → w j <:+ w i) :
    ∃ r,∀ i,r ≤ i → w i = w r := by
  have hlen:Antitone (fun i => (w i).length) := fun i j hij => (hw i j hij).length_le
  obtain ⟨r,hr⟩ := WellFoundedLT.antitone_chain_condition hlen
  exact ⟨r,fun i hi => (hw r i hi).eq_of_length (hr i hi).symm⟩
theorem bl863 {α:Type*} (w:ℕ → List α)
    (hw:∀ i,w (i + 1) <+: w i):∀ i j,i ≤ j → w j <+: w i := by
  intro i j hij
  induction j,hij using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ j hij ih => exact (hw j).trans ih
theorem bl888 {α:Type*} (w:ℕ → List α)
    (hw:∀ i,w (i + 1) <:+ w i):∀ i j,i ≤ j → w j <:+ w i := by
  intro i j hij
  induction j,hij using Nat.le_induction with
  | base => exact List.suffix_refl _
  | succ j hij ih => exact (hw j).trans ih
theorem bl279 {α β:Type*}
    (a b:ℕ → List α) (c:ℕ → β)
    (ha:∀ i,a (i + 1) <+: a i)
    (hb:∀ i,b (i + 1) <:+ b i)
    (hc:∀ i,a (i + 1) = a i → b (i + 1) = b i → c (i + 1) = c i) :
    ∃ r,∀ i,r ≤ i → c i = c r := by
  obtain ⟨ra,hra⟩ := bl277 a (bl863 a ha)
  obtain ⟨rb,hrb⟩ := bl278 b (bl888 b hb)
  let r := max ra rb
  have Ve:∀ i,r ≤ i → c (i + 1) = c i := by
    intro i hi
    apply hc i
    · exact (hra (i + 1) ((le_max_left _ _).trans (hi.trans (Nat.le_succ i)))).trans
        (hra i ((le_max_left _ _).trans hi)).symm
    · exact (hrb (i + 1) ((le_max_right _ _).trans (hi.trans (Nat.le_succ i)))).trans
        (hrb i ((le_max_right _ _).trans hi)).symm
  refine ⟨r,?_⟩
  intro i hi
  induction i,hi using Nat.le_induction with
  | base => rfl
  | succ i hi ih => exact (Ve i hi).trans ih
end ART
namespace ART
theorem bl974 (n:ℕ) (zF:557 ≤ n) :
    (199:ℚ) ≤ (n:ℚ) / 2 - 5 * 15 - 2 := by
  have hn:(557:ℚ) ≤ (n:ℚ) := Nat.cast_le.mpr zF
  calc
    (199:ℚ) ≤ (557:ℚ) / 2 - 5 * 15 - 2 := by norm_num
    _ ≤ (n:ℚ) / 2 - 5 * 15 - 2 :=
      sub_le_sub_right (sub_le_sub_right
        (div_le_div_of_nonneg_right hn (by norm_num)) (5 * 15)) 2
theorem bl63 (n:ℕ) (zF:557 ≤ n) :
    (n:ℚ) / 2 + 6 * 15 + 2 ≤ ((n - 46:ℕ):ℚ) := by
  have hn:(276:ℚ) ≤ (n:ℚ) := (by norm_num:(276:ℚ) ≤ 557).trans (Nat.cast_le.mpr zF)
  have zpB:(138:ℚ) ≤ (n:ℚ) / 2 := by
    have h := div_le_div_of_nonneg_right hn (by norm_num:(0:ℚ) ≤ 2)
    norm_num at h
    exact h
  have h92:(92:ℚ) ≤ (n:ℚ) / 2 - 46 := (le_sub_iff_add_le).mpr (by
    simpa only [show (92:ℚ) + 46 = 138 by norm_num] using zpB)
  have zn6:((n - 46:ℕ):ℚ) + 46 = (n:ℚ) := by
    exact_mod_cast Nat.sub_add_cancel (show 46 ≤ n by omega)
  calc
    (n:ℚ) / 2 + 6 * 15 + 2 = (n:ℚ) / 2 + 92 := by ring
    _ ≤ (n:ℚ) / 2 + ((n:ℚ) / 2 - 46) := add_le_add le_rfl h92
    _ = (n:ℚ) - 46 := by ring
    _ = ((n - 46:ℕ):ℚ) := by rw [← zn6]; ring
end ART
namespace ART
section RankConsequences
variable {m n r:ℕ}
variable {zC:ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
  FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
    FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
theorem Ar38.rel_not_mem_earlier
    (h:Ar38 m n (r + 1) zC) (x:FreeGroup (Fin m))
    (hx:x ∈ rankRels n (r + 1)):x ∉ (⋃ i ≤ r,rankRels n i) := by
  intro zbZ
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp zbZ
  obtain ⟨hir,hxi⟩ := Set.mem_iUnion.mp hi
  exact Set.disjoint_left.mp (h.rel_disjoint i (Nat.lt_succ_of_le hir)) hxi hx
theorem Ar12.not_next_rank_power_of_core
    (h:Ar38 m n (r + 1) zC) {exponent:ℕ}
    {x:FreeGroup (Fin m)} (hx:Ar12 n r exponent x)
    (a:FreeGroup (Fin m)) (ha:IsPrimitive a) (hrel:a ^ n ∈ rankRels n (r + 1)) :
    ¬(List.replicate exponent a.toWord).flatten <:+: x.toWord :=
  (bl854 n r exponent x).mp hx a ha (h.rel_not_mem_earlier _ hrel)
theorem bl1219 (h:Ar38 m n r zC)
    (x:FreeGroup (Fin m)):Ar108 n r x ∈ canonicalWords n r := by
  rw [h.image]
  exact Set.mem_range_self x
theorem bl103 (h:Ar38 m n r zC)
    (x:FreeGroup (Fin m)) (hx:x ∈ canonicalWords n r) :
    x⁻¹ ∈ canonicalWords n r := by
  rw [h.image]
  exact ⟨x⁻¹,by rw [h.inv x,h.fixed x hx]⟩
theorem bl826
    (h:∀ i,i ≤ r → Ar38 m n i zC) (a:FreeGroup (Fin m))
    (hnot:a ^ n ∉ (⋃ i ≤ r,rankRels n i)) :
    a⁻¹ ^ n ∉ (⋃ i ≤ r,rankRels n i) := by
  intro hinv
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hinv
  obtain ⟨hir,hai⟩ := Set.mem_iUnion.mp hi
  have hrel := (h i hir).rel_inv (a⁻¹ ^ n) hai
  rw [inv_pow,inv_inv] at hrel
  exact hnot (Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨hir,hrel⟩⟩)
theorem Ar12.inv_upto
    (h:∀ i,i ≤ r → Ar38 m n i zC)
    {exponent:ℕ} {x:FreeGroup (Fin m)} (hx:Ar12 n r exponent x) :
    Ar12 n r exponent x⁻¹ := by
  apply (bl854 n r exponent x⁻¹).mpr
  intro a ha hnot hsub
  have zrx:(List.replicate exponent a⁻¹.toWord).flatten <:+: x.toWord := by
    simpa only [bl818,FreeGroup.toWord_inv,
      FreeGroup.invRev_invRev] using invRev_isInfix hsub
  exact (bl854 n r exponent x).mp hx a⁻¹ ha.inv
    (bl826 h a hnot) zrx
theorem bl172
    (qO:∀ i,i ≤ r → Ar38 m n i zC)
    (A:FreeGroup (Fin m)) (hA:A ∈ canonicalWords n r)
    (c:FreeGroup (Fin m)) (hc:IsPrimitive c)
    (hnot:c ^ n ∉ (⋃ i ≤ r,rankRels n i))
    (jI:¬(List.replicate 15 c.toWord).flatten <:+:
      FreeGroup.reduceCyclically A.toWord) :
    ¬(List.replicate 45 c.toWord).flatten <:+:
      FreeGroup.reduceCyclically (Ar108 n r (A * A)).toWord := by
  have XM := ((qO r le_rfl).triangle A hA A hA).1
  generalize zph:zC r A A = t at XM
  obtain ⟨p,q,X,d₁,d₂,d₃⟩ := t
  obtain ⟨htri,_,_,_,hcan⟩ :=
    (bl1877 n r A A p q X d₁ d₂ d₃).mp XM
  obtain ⟨ZQ,ZK⟩ := XM.square_body_decompositions
  have h₁ := (bl854 n r 15 d₁⁻¹).mp
    (htri.free.1.inv_upto qO) c hc hnot
  have h₂ := (bl854 n r 15 d₂⁻¹).mp
    (htri.free.2.1.inv_upto qO) c hc hnot
  have h₃ := (bl854 n r 15 d₃).mp htri.free.2.2 c hc hnot
  rw [FreeGroup.toWord_inv] at h₁ h₂
  rw [hcan]
  exact bl184 c.toWord
    (FreeGroup.reduceCyclically.conjugator A.toWord)
    (FreeGroup.reduceCyclically A.toWord) p.toWord q.toWord
    d₁.toWord d₂.toWord d₃.toWord 15 ZQ ZK jI h₁ h₂ h₃
theorem bl104 (h:Ar38 m n r zC)
    (a:FreeGroup (Fin m)) (ha:IsPrimitive a)
    (hnot:a ^ n ∉ (⋃ i ≤ r,rankRels n i))
    (L₁ R₁ L₂ R₂:List (Fin m × Bool))
    (h₁:FreeGroup.mk (L₁ ++ (List.replicate 15 a.toWord).flatten ++ R₁) ∈
      canonicalWords n r ∧
      FreeGroup.IsReduced (L₁ ++ (List.replicate 15 a.toWord).flatten ++ R₁))
    (h₂:FreeGroup.mk (L₂ ++ (List.replicate 15 a.toWord).flatten ++ R₂) ∈
      canonicalWords n r ∧
      FreeGroup.IsReduced (L₂ ++ (List.replicate 15 a.toWord).flatten ++ R₂)) :
    FreeGroup.mk (L₁ ++ (List.replicate 15 a.toWord).flatten ++ R₂) ∈ canonicalWords n r ∧
      FreeGroup.IsReduced (L₁ ++ (List.replicate 15 a.toWord).flatten ++ R₂) := by
  have ZH {T:List (Fin m × Bool)} (hT:FreeGroup.IsReduced T) :
      (FreeGroup.mk T).toWord = T := by rw [FreeGroup.toWord_mk,hT.reduce_eq]
  have hL₁ := ZH h₁.2.left_of_append.left_of_append
  have hR₁ := ZH h₁.2.right_of_append
  have hL₂ := ZH h₂.2.left_of_append.left_of_append
  have hR₂ := ZH h₂.2.right_of_append
  have zbb (L R:List (Fin m × Bool)) :
      FreeGroup.mk (L ++ (List.replicate 15 a.toWord).flatten ++ R) =
        FreeGroup.mk L * a ^ 15 * FreeGroup.mk R := by
    simp only [← FreeGroup.mul_mk,← FreeGroup.pow_mk,FreeGroup.mk_toWord]
  have hred₁:FreeGroup.IsReduced
      ((FreeGroup.mk L₁).toWord ++ (List.replicate 15 a.toWord).flatten ++
        (FreeGroup.mk R₁).toWord) := by rw [hL₁,hR₁]; exact h₁.2
  have hred₂:FreeGroup.IsReduced
      ((FreeGroup.mk L₂).toWord ++ (List.replicate 15 a.toWord).flatten ++
        (FreeGroup.mk R₂).toWord) := by rw [hL₂,hR₂]; exact h₂.2
  obtain ⟨hmem,hred⟩ := h.extend a ha hnot (FreeGroup.mk L₁) (FreeGroup.mk R₁)
    (FreeGroup.mk L₂) (FreeGroup.mk R₂) hred₁ hred₂
    (by rw [← zbb]; exact h₁.1) (by rw [← zbb]; exact h₂.1) 15 le_rfl
  rw [hL₁,hR₂] at hred
  exact ⟨by rw [zbb]; exact hmem,hred⟩
theorem bl112 (h:Ar38 m n r zC)
    (a:FreeGroup (Fin m)) (ha:IsPrimitive a)
    (hnot:a ^ n ∉ (⋃ i ≤ r,rankRels n i))
    (P M D R:List (Fin m × Bool))
    (JH:(List.replicate 15 a.toWord).flatten <:+: M)
    (jD:FreeGroup.mk (P ++ M ++ R) ∈ canonicalWords n r ∧
      FreeGroup.IsReduced (P ++ M ++ R))
    (zbN:FreeGroup.mk (P ++ M ++ D ++ M ++ R) ∈ canonicalWords n r ∧
      FreeGroup.IsReduced (P ++ M ++ D ++ M ++ R)) :
    ∀ N:ℕ,FreeGroup.mk (P ++ M ++ (List.replicate N (D ++ M)).flatten ++ R) ∈
      canonicalWords n r ∧
      FreeGroup.IsReduced (P ++ M ++ (List.replicate N (D ++ M)).flatten ++ R) := by
  obtain ⟨U,V,hM⟩ := JH
  exact bl942
    {L:List (Fin m × Bool) | FreeGroup.mk L ∈ canonicalWords n r ∧ FreeGroup.IsReduced L}
    (List.replicate 15 a.toWord).flatten P M D R U V hM.symm
    (bl104 h a ha hnot) jD zbN
theorem bl1218 (h:Ar38 m n r zC)
    (x:FreeGroup (Fin m)) :
    Ar108 n r (Ar108 n r x) = Ar108 n r x :=
  h.fixed _ (bl1219 h x)
theorem bl1231 (h:Ar38 m n r zC)
    (x:FreeGroup (Fin m)) :
    QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r,rankRels n i))
        (Ar108 n r x) =
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r,rankRels n i)) x :=
  (h.classify _ _).mp (bl1218 h x)
theorem Ar85.canonical_powers_of_marked_core
    (h:Ar38 m n r zC)
    {A p q X d₁ d₂ d₃:FreeGroup (Fin m)}
    (hA:A ∈ canonicalWords n r) (XM:Ar85 n r A A p q X d₁ d₂ d₃)
    (a:FreeGroup (Fin m)) (ha:IsPrimitive a)
    (hnot:a ^ n ∉ (⋃ i ≤ r,rankRels n i))
    (JH:(List.replicate 45 a.toWord).flatten <:+: FreeGroup.reduceCyclically A.toWord) :
    ∃ M:List (Fin m × Bool),
      FreeGroup.reduceCyclically A.toWord = d₂.toWord ++ M ++ d₁.toWord ∧
      (List.replicate 15 a.toWord).flatten <:+: M ∧
      ∀ N:ℕ,(Ar108 n r (A ^ (N + 1))).toWord =
        FreeGroup.reduceCyclically.conjugator A.toWord ++ d₂.toWord ++ M ++
          (List.replicate N (d₃.toWord ++ M)).flatten ++ d₁.toWord ++
            FreeGroup.invRev (FreeGroup.reduceCyclically.conjugator A.toWord) := by
  obtain ⟨htri,_,_,_,hcan⟩ := (bl1877 n r A A p q X d₁ d₂ d₃).mp XM
  obtain ⟨ZQ,ZK⟩ := XM.square_body_decompositions
  have hD₁ := (bl854 n r 15 d₁).mp htri.free.1 a ha hnot
  have hD₂ := (bl854 n r 15 d₂).mp htri.free.2.1 a ha hnot
  let P := FreeGroup.reduceCyclically.conjugator A.toWord
  obtain ⟨M,hW,hp,hq,hM⟩ := bl1198 a.toWord P
    (FreeGroup.reduceCyclically A.toWord) (FreeGroup.invRev P)
    p.toWord q.toWord d₁.toWord d₂.toWord ZQ ZK hD₁ hD₂ JH
  have z9k:A.toWord = (P ++ d₂.toWord) ++ M ++ (d₁.toWord ++ FreeGroup.invRev P) := by
    have Q8 := FreeGroup.reduceCyclically.conj_conjugator_reduceCyclically A.toWord
    rw [hW] at Q8
    simpa only [List.append_assoc] using Q8.symm
  have hraw₂:(Ar108 n r (A * A)).toWord =
      (P ++ d₂.toWord) ++ M ++ d₃.toWord ++ M ++ (d₁.toWord ++ FreeGroup.invRev P) := by
    rw [hcan,hp,hq]
    simp only [List.append_assoc]
  have jD:FreeGroup.mk ((P ++ d₂.toWord) ++ M ++ (d₁.toWord ++ FreeGroup.invRev P)) ∈
      canonicalWords n r ∧
      FreeGroup.IsReduced ((P ++ d₂.toWord) ++ M ++ (d₁.toWord ++ FreeGroup.invRev P)) := by
    rw [← z9k,FreeGroup.mk_toWord]
    exact ⟨hA,FreeGroup.isReduced_toWord⟩
  have zbN:FreeGroup.mk ((P ++ d₂.toWord) ++ M ++ d₃.toWord ++ M ++
      (d₁.toWord ++ FreeGroup.invRev P)) ∈ canonicalWords n r ∧
      FreeGroup.IsReduced ((P ++ d₂.toWord) ++ M ++ d₃.toWord ++ M ++
        (d₁.toWord ++ FreeGroup.invRev P)) := by
    rw [← hraw₂,FreeGroup.mk_toWord]
    exact ⟨bl1219 h _,FreeGroup.isReduced_toWord⟩
  have ZCH := bl112 h a ha hnot (P ++ d₂.toWord) M
    d₃.toWord (d₁.toWord ++ FreeGroup.invRev P) hM jD zbN
  let L:FreeGroup (Fin m) := FreeGroup.mk (P ++ d₂.toWord ++ M)
  let b:FreeGroup (Fin m) := FreeGroup.mk (d₃.toWord ++ M)
  let R:FreeGroup (Fin m) := FreeGroup.mk (d₁.toWord ++ FreeGroup.invRev P)
  have zbb (N:ℕ):FreeGroup.mk ((P ++ d₂.toWord) ++ M ++
      (List.replicate N (d₃.toWord ++ M)).flatten ++ (d₁.toWord ++ FreeGroup.invRev P)) =
      L * b ^ N * R := by
    simp only [L,b,R,FreeGroup.pow_mk,FreeGroup.mul_mk,List.append_assoc]
  have zhf:A = L * R := by
    have heq := congrArg FreeGroup.mk z9k
    simpa only [L,R,← FreeGroup.mul_mk,FreeGroup.mk_toWord,mul_assoc] using heq
  have h₂group:Ar108 n r (A * A) = L * b * R := by
    have heq := congrArg FreeGroup.mk hraw₂
    simpa only [L,b,R,← FreeGroup.mul_mk,FreeGroup.mk_toWord,mul_assoc] using heq
  let φ := QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r,rankRels (m := m) n i))
  have hAq:φ A = φ L * φ R := by rw [← map_mul,← zhf]
  have h₂q:(φ A) ^ 2 = φ L * φ b * φ R := by
    calc
      _ = φ (A * A) := by rw [map_mul,pow_two]
      _ = φ (Ar108 n r (A * A)) := (bl1231 h _).symm
      _ = _ := by rw [h₂group,map_mul,map_mul]
  have zdR := bl1144 (φ A) (φ L) (φ b) (φ R) hAq h₂q
  refine ⟨M,hW,hM,?_⟩
  intro N
  have heq:Ar108 n r (A ^ (N + 1)) =
      FreeGroup.mk ((P ++ d₂.toWord) ++ M ++ (List.replicate N (d₃.toWord ++ M)).flatten ++
        (d₁.toWord ++ FreeGroup.invRev P)) := by
    calc
      _ = Ar108 n r (FreeGroup.mk ((P ++ d₂.toWord) ++ M ++
          (List.replicate N (d₃.toWord ++ M)).flatten ++ (d₁.toWord ++ FreeGroup.invRev P))) := by
        apply (h.classify _ _).mpr
        change φ (A ^ (N + 1)) = _
        rw [zbb,map_mul,map_mul,map_pow,map_pow]
        exact zdR N
      _ = _ := h.fixed _ (ZCH N).1
  have ZH := congrArg FreeGroup.toWord heq
  rw [FreeGroup.toWord_mk,(ZCH N).2.reduce_eq] at ZH
  simpa only [List.append_assoc] using ZH
theorem bl1213 {i j:ℕ}
    (hi:Ar38 m n i zC) (hj:Ar38 m n j zC)
    (hij:i ≤ j) (x:FreeGroup (Fin m)) :
    Ar108 n j (Ar108 n i x) = Ar108 n j x := by
  apply (hj.classify _ _).mpr
  exact QuotientGroup.eq_iff_div_mem.mpr (bl1245 hij
    (QuotientGroup.eq_iff_div_mem.mp (bl1231 hi x)))
theorem bl1222 (h:Ar38 m n r zC)
    (x y:FreeGroup (Fin m)) :
    Ar108 n r (Ar108 n r x * y) = Ar108 n r (x * y) := by
  apply (h.classify _ _).mpr
  rw [map_mul,map_mul,bl1231 h x]
theorem bl1223 (h:Ar38 m n r zC)
    (x y:FreeGroup (Fin m)) :
    Ar108 n r (x * Ar108 n r y) = Ar108 n r (x * y) := by
  apply (h.classify _ _).mpr
  rw [map_mul,map_mul,bl1231 h y]
theorem bl100 (h:∀ i,Ar38 m n i zC) :
    ∀ i j,i ≤ j → canonicalWords (m := m) n j ⊆ canonicalWords n i := by
  intro i j hij
  induction j,hij using Nat.le_induction with
  | base => exact Set.Subset.rfl
  | succ j hij ih =>
    have VZ:canonicalWords (m := m) n (j + 1) ⊆ canonicalWords n j := by
      simpa only [Nat.add_sub_cancel] using (h (j + 1)).nested (Nat.zero_lt_succ j)
    exact VZ.trans ih
theorem bl101
    (h:∀ j,j ≤ r → Ar38 m n j zC) :
    ∀ i j,i ≤ j → j ≤ r → canonicalWords (m := m) n j ⊆ canonicalWords n i := by
  intro i j hij
  induction j,hij using Nat.le_induction with
  | base => intro _; exact Set.Subset.rfl
  | succ j hij ih =>
    intro hjr
    have VZ:canonicalWords (m := m) n (j + 1) ⊆ canonicalWords n j := by
      simpa only [Nat.add_sub_cancel] using (h (j + 1) hjr).nested (Nat.zero_lt_succ j)
    exact VZ.trans (ih (by omega))
theorem bl1127 (h:Ar38 m n r zC)
    (A:FreeGroup (Fin m)) (hA:A ∈ canonicalWords n r)
    (P a:FreeGroup (Fin m)) (hp:P.toWord <+: A.toWord) (ha:IsPrimitive a)
    (hnot:a ^ n ∉ (⋃ i ≤ r,rankRels n i)) (L:List (Fin m × Bool))
    (hP:P.toWord = L ++ (List.replicate 30 a.toWord).flatten) :
    L ++ (List.replicate 15 a.toWord).flatten <+:
      (Ar108 n r P).toWord := by
  obtain ⟨p,d₁,d₃,htri,ZQ,hcan⟩ := h.prefix_triangle A hA P hp
  have hno:¬(List.replicate 15 a.toWord).flatten <:+: d₁.toWord :=
    (bl854 n r 15 d₁).mp htri.free.1 a ha hnot
  have vI:(L ++ (List.replicate 15 a.toWord).flatten) ++
      (List.replicate 15 a.toWord).flatten = p.toWord ++ d₁.toWord := by
    calc
      _ = L ++ (List.replicate (15 + 15) a.toWord).flatten := by
        rw [List.append_assoc,← List.flatten_append,← List.replicate_add]
      _ = P.toWord := hP.symm
      _ = _ := ZQ
  exact (bl864 _ _ _ _ vI hno).trans ⟨d₃.toWord,hcan.symm⟩
theorem bl1134 (h:Ar38 m n r zC)
    (A B:FreeGroup (Fin m)) (hA:A ∈ canonicalWords n r) (hB:B ∈ canonicalWords n r)
    (a:FreeGroup (Fin m)) (ha:IsPrimitive a)
    (hnot:a ^ n ∉ (⋃ i ≤ r,rankRels n i)) (U T:List (Fin m × Bool))
    (VQ:B.toWord = U ++ (List.replicate 15 a.toWord).flatten ++ T)
    (q5:A.toWord.length ≤ U.length) :
    T <:+ (Ar108 n r (A * B)).toWord := by
  have XM := (h.triangle A hA B hB).1
  generalize zph:zC r A B = t at XM
  obtain ⟨p,q,X,d₁,d₂,d₃⟩ := t
  obtain ⟨htri,ZQ,ZK,_,hcan⟩ :=
    (bl1877 n r A B p q X d₁ d₂ d₃).mp XM
  have ZzG := congrArg List.length ZQ
  simp only [List.length_append] at ZzG
  have hP:X⁻¹.toWord.length ≤ U.length := by
    rw [FreeGroup.toWord_inv,FreeGroup.invRev_length]
    omega
  have hno:¬(List.replicate 15 a.toWord).flatten <:+: d₂.toWord :=
    (bl854 n r 15 d₂).mp htri.free.2.1 a ha hnot
  have XC:T <:+ q.toWord := bl887 U
    (List.replicate 15 a.toWord).flatten T X⁻¹.toWord d₂.toWord q.toWord
      (VQ.symm.trans ZK) hP hno
  exact XC.trans ⟨p.toWord ++ d₃.toWord,hcan.symm⟩
theorem bl1214 (h:∀ i,Ar38 m n i zC)
    {i j:ℕ} (hij:i ≤ j) (x:FreeGroup (Fin m)) :
    Ar108 n j (Ar108 n i x) = Ar108 n j x := by
  apply ((h j).classify _ _).mpr
  have hmem:Ar108 n i x / x ∈
      Subgroup.normalClosure (⋃ k ≤ i,rankRels n k) :=
    QuotientGroup.eq_iff_div_mem.mp (bl1231 (h i) x)
  exact QuotientGroup.eq_iff_div_mem.mpr (bl1245 hij hmem)
theorem bl1221 (h:∀ i,Ar38 m n i zC)
    {i j:ℕ} (hij:i ≤ j) (x y:FreeGroup (Fin m)) :
    Ar108 n j (Ar108 n i x * Ar108 n i y) =
      Ar108 n j (x * y) := by
  calc
    Ar108 n j (Ar108 n i x * Ar108 n i y) =
        Ar108 n j
          (Ar108 n j (Ar108 n i x) *
            Ar108 n j (Ar108 n i y)) := by
      rw [bl1222 (h j),bl1223 (h j)]
    _ = Ar108 n j (Ar108 n j x * Ar108 n j y) := by
      rw [bl1214 h hij,bl1214 h hij]
    _ = Ar108 n j (x * y) := by
      rw [bl1222 (h j),bl1223 (h j)]
theorem bl1228
    (h:∀ i,Ar38 m n i zC) (x:FreeGroup (Fin m)) (s:ℕ)
    (hs:∀ i,s ≤ i → Ar108 n i x = Ar108 n s x) :
    ∀ i,Ar108 n s x ∈ canonicalWords n i := by
  intro i
  by_cases hi:i ≤ s
  · exact bl100 h i s hi (bl1219 (h s) x)
  · have hsi:s ≤ i := (lt_of_not_ge hi).le
    rw [← hs i hsi]
    exact bl1219 (h i) x
theorem IsCubeFree.mem_canonicalWords
    (h:∀ i,Ar38 m n i zC) (zF:557 ≤ n)
    {x:FreeGroup (Fin m)} (hx:IsCubeFree x.toWord) :
    ∀ i,x ∈ canonicalWords n i := by
  have hq:(557:ℚ) ≤ (n:ℚ) := Nat.cast_le.mpr zF
  have Qe:(3:ℚ) ≤ (n:ℚ) / 2 - 5 * 15 - 2 := by
    calc
      (3:ℚ) ≤ (557:ℚ) / 2 - 5 * 15 - 2 := by norm_num
      _ ≤ (n:ℚ) / 2 - 5 * 15 - 2 :=
        sub_le_sub_right (sub_le_sub_right (div_le_div_of_nonneg_right hq (by norm_num)) _) _
  intro i
  induction i with
  | zero =>
    rw [bl114]
    exact Set.mem_univ x
  | succ i ih =>
    apply (h (i + 1)).immediate (Nat.zero_lt_succ i) x
    · simpa using ih
    · exact hx.not_hasLargeRankPower n (i + 1) _ Qe
theorem bl1225
    (h:∀ i,Ar38 m n i zC)
    (A B:FreeGroup (Fin m)) (hA:∀ i,A ∈ canonicalWords n i)
    (hB:∀ i,B ∈ canonicalWords n i) :
    ∃ r,∀ i,r ≤ i → Ar108 n i (A * B) = Ar108 n r (A * B) := by
  let t := fun i => zC i A B
  let p := fun i => (t i).1
  let q := fun i => (t i).2.1
  let X := fun i => (t i).2.2.1
  let d₁ := fun i => (t i).2.2.2.1
  let d₂ := fun i => (t i).2.2.2.2.1
  let d₃ := fun i => (t i).2.2.2.2.2
  have XM (i:ℕ) :
      Ar85 n i A B (p i) (q i) (X i) (d₁ i) (d₂ i) (d₃ i) := by
    exact ((h i).triangle A (hA i) B (hB i)).1
  have Ve (i:ℕ):X (i + 1) = X i ∧
      (p (i + 1)).toWord <+: (p i).toWord ∧
      (q (i + 1)).toWord <:+ (q i).toWord ∧
      (d₁ (i + 1) = d₁ i → d₂ (i + 1) = d₂ i → d₃ (i + 1) = d₃ i) := by
    have hc := ((h (i + 1)).triangle A (hA (i + 1)) B (hB (i + 1))).2
      (Nat.zero_lt_succ i)
    simpa only [Nat.add_sub_cancel] using hc
  apply bl279
    (fun i => (p i).toWord) (fun i => (q i).toWord)
    (fun i => Ar108 n i (A * B))
    (fun i => (Ve i).2.1) (fun i => (Ve i).2.2.1)
  intro i hp hq
  have hp':p (i + 1) = p i := FreeGroup.toWord_injective hp
  have hq':q (i + 1) = q i := FreeGroup.toWord_injective hq
  have hd₁:d₁ (i + 1) = d₁ i := by
    have heq:p i * d₁ (i + 1) * X i = p i * d₁ i * X i := by
      calc
        p i * d₁ (i + 1) * X i = A := by
          simpa only [hp',(Ve i).1] using (XM (i + 1)).left.symm
        _ = p i * d₁ i * X i := (XM i).left
    exact mul_left_cancel (mul_right_cancel heq)
  have hd₂:d₂ (i + 1) = d₂ i := by
    have heq:(X i)⁻¹ * d₂ (i + 1) * q i = (X i)⁻¹ * d₂ i * q i := by
      calc
        (X i)⁻¹ * d₂ (i + 1) * q i = B := by
          simpa only [hq',(Ve i).1] using (XM (i + 1)).right.symm
        _ = (X i)⁻¹ * d₂ i * q i := (XM i).right
    exact mul_left_cancel (mul_right_cancel heq)
  have hd₃ := (Ve i).2.2.2 hd₁ hd₂
  calc
    Ar108 n (i + 1) (A * B) = p (i + 1) * d₃ (i + 1) * q (i + 1) :=
      (XM (i + 1)).product
    _ = p i * d₃ i * q i := by rw [hp',hq',hd₃]
    _ = Ar108 n i (A * B) := (XM i).product.symm
theorem bl1224
    (h:∀ i,Ar38 m n i zC) (x y:FreeGroup (Fin m))
    (hx:∃ s,∀ i,s ≤ i → Ar108 n i x = Ar108 n s x)
    (hy:∃ s,∀ i,s ≤ i → Ar108 n i y = Ar108 n s y) :
    ∃ s,∀ i,s ≤ i → Ar108 n i (x * y) = Ar108 n s (x * y) := by
  obtain ⟨rx,hx⟩ := hx
  obtain ⟨ry,hy⟩ := hy
  let R := max rx ry
  have hxR:∀ i,R ≤ i → Ar108 n i x = Ar108 n R x := by
    intro i hi
    exact (hx i ((le_max_left _ _).trans hi)).trans (hx R (le_max_left _ _)).symm
  have hyR:∀ i,R ≤ i → Ar108 n i y = Ar108 n R y := by
    intro i hi
    exact (hy i ((le_max_right _ _).trans hi)).trans (hy R (le_max_right _ _)).symm
  obtain ⟨t,ht⟩ := bl1225 h
    (Ar108 n R x) (Ar108 n R y)
    (bl1228 h x R hxR)
    (bl1228 h y R hyR)
  refine ⟨max R t,?_⟩
  intro i hi
  calc
    Ar108 n i (x * y) =
        Ar108 n i (Ar108 n R x * Ar108 n R y) :=
      (bl1221 h ((le_max_left _ _).trans hi) x y).symm
    _ = Ar108 n t (Ar108 n R x * Ar108 n R y) :=
      ht i ((le_max_right _ _).trans hi)
    _ = Ar108 n (max R t) (Ar108 n R x * Ar108 n R y) :=
      (ht (max R t) (le_max_right _ _)).symm
    _ = Ar108 n (max R t) (x * y) :=
      bl1221 h (le_max_left _ _) x y
end RankConsequences
end ART
namespace ART
private abbrev Ar11 {m:ℕ} (n j:ℕ) (A:FreeGroup (Fin m))
    (L u R:List (Fin m × Bool)):Prop :=
    0 < j ∧
        A.toWord = L ++ u ++ R ∧
        (∃ a:FreeGroup (Fin m),∃ K:ℕ,a ^ n ∈ rankRels n j ∧
          u <+: (List.replicate K a.toWord).flatten) ∧
        ∀ L' u' R':List (Fin m × Bool),A.toWord = L' ++ u' ++ R' →
          (∃ b:FreeGroup (Fin m),∃ K:ℕ,b ^ n ∈ rankRels n j ∧
            u' <+: (List.replicate K b.toWord).flatten) →
          L'.length ≤ L.length →
          L.length + u.length ≤ L'.length + u'.length → u'.length ≤ u.length
theorem bl850 {m:ℕ} (n j:ℕ) (A:FreeGroup (Fin m))
    (L u R:List (Fin m × Bool)) :
    Ar11 n j A L u R ↔ 0 < j ∧
      A.toWord = L ++ u ++ R ∧
      (∃ a:FreeGroup (Fin m),∃ K:ℕ,a ^ n ∈ rankRels n j ∧
        u <+: (List.replicate K a.toWord).flatten) ∧
      ∀ L' u' R':List (Fin m × Bool),A.toWord = L' ++ u' ++ R' →
        (∃ b:FreeGroup (Fin m),∃ K:ℕ,b ^ n ∈ rankRels n j ∧
          u' <+: (List.replicate K b.toWord).flatten) →
        L'.length ≤ L.length →
        L.length + u.length ≤ L'.length + u'.length → u'.length ≤ u.length := by
  rfl
private abbrev IsRankTurn {m:ℕ} (n r:ℕ) (A B:FreeGroup (Fin m)):Prop :=
    A ∈ canonicalWords n (r - 1) ∧
        ∃ L u R:List (Fin m × Bool),∃ a:FreeGroup (Fin m),∃ K:ℕ,
          Ar11 n r A L u R ∧ a ^ n ∈ rankRels n r ∧
          u <+: (List.replicate K a.toWord).flatten ∧
          B = Ar108 n (r - 1)
            (FreeGroup.mk L * (a ^ n)⁻¹ * FreeGroup.mk u * FreeGroup.mk R)
theorem isRankTurn_iff {m:ℕ} (n r:ℕ) (A B:FreeGroup (Fin m)) :
    IsRankTurn n r A B ↔ A ∈ canonicalWords n (r - 1) ∧
      ∃ L u R:List (Fin m × Bool),∃ a:FreeGroup (Fin m),∃ K:ℕ,
        Ar11 n r A L u R ∧ a ^ n ∈ rankRels n r ∧
        u <+: (List.replicate K a.toWord).flatten ∧
        B = Ar108 n (r - 1)
          (FreeGroup.mk L * (a ^ n)⁻¹ * FreeGroup.mk u * FreeGroup.mk R) := by
  rfl
theorem IsRankTurn.mem_canonicalWords {m n r:ℕ}
    {zC:ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (zP:Ar38 m n (r - 1) zC)
    {A B:FreeGroup (Fin m)} (JQ:IsRankTurn n r A B) :
    B ∈ canonicalWords n (r - 1) := by
  obtain ⟨_,L,u,R,a,K,_,_,_,hB⟩ := (isRankTurn_iff n r A B).mp JQ
  rw [hB]
  exact bl1219 zP _
theorem IsRankTurn.preserves_coset {m n r:ℕ}
    {zC:ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (zP:Ar38 m n (r - 1) zC)
    {A B:FreeGroup (Fin m)} (JQ:IsRankTurn n r A B) :
    QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r,rankRels n i)) B =
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r,rankRels n i)) A := by
  obtain ⟨_,L,u,R,a,K,hmax,hrel,_,hB⟩ := (isRankTurn_iff n r A B).mp JQ
  have ZH := ((bl850 n r A L u R).mp hmax).2.1
  have hA:A = FreeGroup.mk L * FreeGroup.mk u * FreeGroup.mk R := by
    simpa only [← FreeGroup.mul_mk,FreeGroup.mk_toWord] using congrArg FreeGroup.mk ZH
  let X := FreeGroup.mk L * (a ^ n)⁻¹ * FreeGroup.mk u * FreeGroup.mk R
  let f := QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r,rankRels (m := m) n i))
  have hBX:f B = f X := by
    rw [hB]
    apply QuotientGroup.eq_iff_div_mem.mpr
    apply bl1245 (Nat.sub_le r 1)
    exact QuotientGroup.eq_iff_div_mem.mp (bl1231 zP X)
  have ZwT:a ^ n ∈ Subgroup.normalClosure (⋃ i ≤ r,rankRels n i) :=
    Subgroup.subset_normalClosure (Set.mem_iUnion.mpr
      ⟨r,Set.mem_iUnion.mpr ⟨le_rfl,hrel⟩⟩)
  have ZoQ:f (a ^ n) = 1 := (QuotientGroup.eq_one_iff _).mpr ZwT
  apply hBX.trans
  simp only [X,hA,map_mul,map_inv,ZoQ,inv_one,mul_one]
  rfl
end ART
namespace ART
theorem bl238 (m n:ℕ)
    {zC:ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)} (_hm:2 ≤ m) (_hn:Odd n)
    (_hbound:557 ≤ n) (i:ℕ) (qO:Ar38 m n i zC) (b:FreeGroup (Fin m)) (hb:IsPrimitive b)
    (hcyc:FreeGroup.IsCyclicallyReduced b.toWord)
    (hnot:b ^ n ∉ (⋃ j ≤ i,rankRels n j))
    (hocc:∃ A ∈ canonicalWords n i,
      (List.replicate 15 b.toWord).flatten <:+: A.toWord)
    (N:ℕ) (hN:15 ≤ N) :
    ∃ A ∈ canonicalWords n i,
      (List.replicate N b.toWord).flatten <:+: A.toWord := by
  obtain ⟨A,hA,L,R,ZH⟩ := hocc
  have hred:FreeGroup.IsReduced
      (L ++ (List.replicate 15 b.toWord).flatten ++ R) := by
    rw [ZH]
    exact FreeGroup.isReduced_toWord
  have hL:FreeGroup.IsReduced L := hred.left_of_append.left_of_append
  have hR:FreeGroup.IsReduced R := hred.right_of_append
  have zbc:(FreeGroup.mk L).toWord = L := by
    rw [FreeGroup.toWord_mk,hL.reduce_eq]
  have zdQ:(FreeGroup.mk R).toWord = R := by
    rw [FreeGroup.toWord_mk,hR.reduce_eq]
  have zbb:FreeGroup.mk L * b ^ 15 * FreeGroup.mk R = A := by
    have hg := congrArg FreeGroup.mk ZH
    simpa only [← bl1902 b hcyc 15,
      ← FreeGroup.mul_mk,FreeGroup.mk_toWord] using hg
  have hred':FreeGroup.IsReduced
      ((FreeGroup.mk L).toWord ++ (List.replicate 15 b.toWord).flatten ++
        (FreeGroup.mk R).toWord) := by
    rw [zbc,zdQ]
    exact hred
  have hmem:FreeGroup.mk L * b ^ 15 * FreeGroup.mk R ∈ canonicalWords n i := by
    rw [zbb]
    exact hA
  obtain ⟨hnew,zPK⟩ := (qO).extend b hb hnot
    (FreeGroup.mk L) (FreeGroup.mk R) (FreeGroup.mk L) (FreeGroup.mk R)
    hred' hred' hmem hmem N hN
  refine ⟨FreeGroup.mk L * b ^ N * FreeGroup.mk R,hnew,L,R,?_⟩
  rw [zbc,zdQ] at zPK
  rw [← FreeGroup.mk_toWord (x := b ^ N),bl1902 b hcyc N,
    FreeGroup.mul_mk,FreeGroup.mul_mk,FreeGroup.toWord_mk,zPK.reduce_eq]
theorem bl120 (m n:ℕ)
    {zC:ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)} (_hm:2 ≤ m) (_hn:Odd n)
    (_hbound:557 ≤ n) (r:ℕ) (qO:Ar38 m n r zC) (a:FreeGroup (Fin m)) (ha:IsPrimitive a)
    (hcyc:FreeGroup.IsCyclicallyReduced a.toWord)
    (hnot:a ^ n ∉ (⋃ i ≤ r,rankRels n i))
    (A:FreeGroup (Fin m)) (hA:A ∈ canonicalWords n r)
    (L R:List (Fin m × Bool))
    (Qj:A.toWord = L ++ (List.replicate 60 a.toWord).flatten ++ R) :
    ∃ X:FreeGroup (Fin m),
      FreeGroup.mk L * a ^ 15 * X ∈ canonicalWords n r ∧
      FreeGroup.IsReduced (L ++ (List.replicate 15 a.toWord).flatten ++ X.toWord) ∧
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r,rankRels n i)) X =
        QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r,rankRels n i)) (a ^ 15) ∧
      ∃ D:FreeGroup (Fin m),∃ v:List (Fin m × Bool),
        Ar12 n r 15 D ∧ v <+: (List.replicate 15 a.toWord).flatten ∧
          X.toWord = v ++ D.toWord := by
  let P := FreeGroup.mk (L ++ (List.replicate 30 a.toWord).flatten)
  have z8s:L ++ (List.replicate 30 a.toWord).flatten <+: A.toWord := by
    rw [Qj]
    have Z4:L ++ (List.replicate 30 a.toWord).flatten <+:
        L ++ (List.replicate 60 a.toWord).flatten := by
      obtain ⟨T,hT⟩ := bl756 a.toWord (show 30 ≤ 60 by omega)
      exact ⟨T,by rw [List.append_assoc,hT]⟩
    exact Z4.trans (List.prefix_append _ R)
  have ZHW:FreeGroup.IsReduced (L ++ (List.replicate 30 a.toWord).flatten) :=
    FreeGroup.isReduced_toWord.artFactor z8s.isInfix
  have Y0:P.toWord = L ++ (List.replicate 30 a.toWord).flatten := by
    rw [FreeGroup.toWord_mk,ZHW.reduce_eq]
  have z8t:P.toWord <+: A.toWord := by rw [Y0]; exact z8s
  obtain ⟨Xword,zqC⟩ := bl1127 (qO)
    A hA P a z8t ha hnot L Y0
  have z2s:FreeGroup.IsReduced Xword := by
    have hred:FreeGroup.IsReduced
        ((L ++ (List.replicate 15 a.toWord).flatten) ++ Xword) := by
      rw [zqC]
      exact FreeGroup.isReduced_toWord
    exact hred.right_of_append
  let X := FreeGroup.mk Xword
  have hX:X.toWord = Xword := by rw [FreeGroup.toWord_mk,z2s.reduce_eq]
  have hcan:Ar108 n r P = FreeGroup.mk L * a ^ 15 * X := by
    have hg := congrArg FreeGroup.mk zqC
    simpa only [← bl1902 a hcyc 15,
      ← FreeGroup.mul_mk,FreeGroup.mk_toWord] using hg.symm
  have ZwU:P = FreeGroup.mk L * a ^ 30 := by
    rw [← FreeGroup.mk_toWord (x := a ^ 30),bl1902 a hcyc 30,
      FreeGroup.mul_mk]
  refine ⟨X,?_,?_,?_,?_⟩
  · rw [← hcan]
    exact bl1219 (qO) P
  · rw [hX,zqC]
    exact FreeGroup.isReduced_toWord
  · have GD := bl1231 (qO) P
    rw [hcan,ZwU,map_mul,map_mul,map_mul] at GD
    have h30:a ^ 30 = a ^ 15 * a ^ 15 := pow_add a 15 15
    rw [h30,map_mul,mul_assoc] at GD
    exact mul_left_cancel (mul_left_cancel GD)
  · obtain ⟨p,d₁,d₃,htri,ZQ,zGF⟩ :=
      (qO).prefix_triangle A hA P z8t
    have hno:¬(List.replicate 15 a.toWord).flatten <:+: d₁.toWord :=
      (bl854 n r 15 d₁).mp htri.free.1 a ha hnot
    have vI:P.toWord = (L ++ (List.replicate 15 a.toWord).flatten) ++
        (List.replicate 15 a.toWord).flatten := by
      rw [Y0,List.append_assoc,← List.flatten_append,← List.replicate_add]
    have Z4:L ++ (List.replicate 15 a.toWord).flatten <+: p.toWord :=
      bl864 _ _ _ _ (vI.symm.trans ZQ) hno
    obtain ⟨v,hv⟩ := Z4
    have zof:v <+: (List.replicate 15 a.toWord).flatten := by
      have hpP:p.toWord <+: P.toWord := ⟨d₁.toWord,ZQ.symm⟩
      rw [vI,← hv,List.prefix_append_right_inj] at hpP
      exact hpP
    refine ⟨d₃,v,htri.free.2.2,zof,?_⟩
    rw [hX]
    apply List.append_cancel_left (as := L ++ (List.replicate 15 a.toWord).flatten)
    calc
      _ = (Ar108 n r P).toWord := zqC
      _ = p.toWord ++ d₃.toWord := zGF
      _ = _ := by rw [← hv,List.append_assoc]
theorem bl118 (m n:ℕ)
    {zC:ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)} (hm:2 ≤ m) (hn:Odd n)
    (zF:557 ≤ n) (r:ℕ) (qO:∀ j,j ≤ r → Ar38 m n j zC) (a:FreeGroup (Fin m)) (ha:IsPrimitive a)
    (hcyc:FreeGroup.IsCyclicallyReduced a.toWord)
    (hnot:a ^ n ∉ (⋃ i ≤ r,rankRels n i))
    (A:FreeGroup (Fin m)) (hA:A ∈ canonicalWords n r)
    (L R:List (Fin m × Bool))
    (Qj:A.toWord = L ++ (List.replicate 60 a.toWord).flatten ++ R) :
    ∃ Y:FreeGroup (Fin m),
      Y * a ^ 15 * FreeGroup.mk R ∈ canonicalWords n r ∧
      FreeGroup.IsReduced (Y.toWord ++ (List.replicate 15 a.toWord).flatten ++ R) ∧
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r,rankRels n i)) Y =
        QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r,rankRels n i)) (a ^ 15) ∧
      ∃ D:FreeGroup (Fin m),∃ v:List (Fin m × Bool),
        Ar12 n r 15 D ∧ v <:+ (List.replicate 15 a.toWord).flatten ∧
          Y.toWord = D.toWord ++ v := by
  have z1r:A⁻¹.toWord = FreeGroup.invRev R ++
      (List.replicate 60 a⁻¹.toWord).flatten ++ FreeGroup.invRev L := by
    simp only [FreeGroup.toWord_inv,Qj,FreeGroup.invRev_append,
      bl818,List.append_assoc]
  obtain ⟨X,hmem,hred,heq,hend⟩ := bl120 m n hm hn zF r (qO r le_rfl)
    a⁻¹ ha.inv (bl188 a hcyc)
    (bl826 (qO) a hnot)
    A⁻¹ (bl103 ((qO r le_rfl)) A hA)
    (FreeGroup.invRev R) (FreeGroup.invRev L) z1r
  refine ⟨X⁻¹,?_,?_,?_,?_⟩
  · rw [← FreeGroup.inv_mk] at hmem
    have hinv := bl103 ((qO r le_rfl)) _ hmem
    simpa only [mul_inv_rev,inv_pow,inv_inv,mul_assoc] using hinv
  · have ZwV:FreeGroup.IsReduced (FreeGroup.invRev
        (FreeGroup.invRev R ++ (List.replicate 15 a⁻¹.toWord).flatten ++ X.toWord)) := by
      apply FreeGroup.isReduced_iff_reduce_eq.mpr
      rw [FreeGroup.reduce_invRev,hred.reduce_eq]
    simpa only [FreeGroup.toWord_inv,FreeGroup.invRev_append,bl818,
      FreeGroup.invRev_invRev,List.append_assoc] using ZwV
  · rw [map_inv,heq,← map_inv,inv_pow,inv_inv]
  · obtain ⟨D,v,hD,hv,Zco⟩ := hend
    refine ⟨D⁻¹,FreeGroup.invRev v,
      hD.inv_upto (qO),?_,?_⟩
    · simpa only [bl818,FreeGroup.toWord_inv,
        FreeGroup.invRev_invRev] using bl820 hv
    · rw [FreeGroup.toWord_inv,Zco,FreeGroup.invRev_append,FreeGroup.toWord_inv]
theorem bl124 (m n:ℕ)
    {zC:ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)} (hm:2 ≤ m) (hn:Odd n)
    (zF:557 ≤ n) (r:ℕ) (qO:∀ j,j ≤ r → Ar38 m n j zC) (a:FreeGroup (Fin m)) (ha:IsPrimitive a)
    (hcyc:FreeGroup.IsCyclicallyReduced a.toWord)
    (hnot:a ^ n ∉ (⋃ i ≤ r,rankRels n i))
    (hocc:∃ A ∈ canonicalWords n r,
      (List.replicate 15 a.toWord).flatten <:+: A.toWord) :
    ∃ Y X:FreeGroup (Fin m),
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r,rankRels n i)) Y =
        QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r,rankRels n i)) (a ^ 15) ∧
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r,rankRels n i)) X =
        QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r,rankRels n i)) (a ^ 15) ∧
      (∃ D:FreeGroup (Fin m),∃ v:List (Fin m × Bool),
        Ar12 n r 15 D ∧ v <:+ (List.replicate 15 a.toWord).flatten ∧
          Y.toWord = D.toWord ++ v) ∧
      (∃ D:FreeGroup (Fin m),∃ v:List (Fin m × Bool),
        Ar12 n r 15 D ∧ v <+: (List.replicate 15 a.toWord).flatten ∧
          X.toWord = v ++ D.toWord) ∧
      ∀ M,60 ≤ M →
      (Ar108 n r (a ^ M)).toWord =
        Y.toWord ++ (List.replicate (M - 30) a.toWord).flatten ++ X.toWord := by
  obtain ⟨A,hA,L,R,ZH⟩ := bl238 m n hm hn zF r (qO r le_rfl) a ha
    hcyc hnot hocc 60 (by omega)
  obtain ⟨X,ZHX,z2s,hXeq,Zco⟩ := bl120 m n hm hn zF r (qO r le_rfl) a ha
    hcyc hnot A hA L R ZH.symm
  obtain ⟨Y,ZHY,ZwW,hYeq,ZqQ⟩ := bl118 m n hm hn zF r qO a ha
    hcyc hnot A hA L R ZH.symm
  have hraw:FreeGroup.IsReduced (L ++ (List.replicate 60 a.toWord).flatten ++ R) := by
    rw [ZH]
    exact FreeGroup.isReduced_toWord
  have zbc:(FreeGroup.mk L).toWord = L := by
    rw [FreeGroup.toWord_mk,
      FreeGroup.IsReduced.reduce_eq hraw.left_of_append.left_of_append]
  have zdQ:(FreeGroup.mk R).toWord = R := by
    rw [FreeGroup.toWord_mk,FreeGroup.IsReduced.reduce_eq hraw.right_of_append]
  have hXred':FreeGroup.IsReduced
      ((FreeGroup.mk L).toWord ++ (List.replicate 15 a.toWord).flatten ++ X.toWord) := by
    rw [zbc]
    exact z2s
  have hYred':FreeGroup.IsReduced
      (Y.toWord ++ (List.replicate 15 a.toWord).flatten ++ (FreeGroup.mk R).toWord) := by
    rw [zdQ]
    exact ZwW
  refine ⟨Y,X,hYeq,hXeq,ZqQ,Zco,?_⟩
  intro M hM
  obtain ⟨hmem,hred⟩ := ((qO r le_rfl)).extend a ha hnot
    Y (FreeGroup.mk R) (FreeGroup.mk L) X hYred' hXred' ZHY ZHX (M - 30) (by omega)
  have zdR :
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r,rankRels n i))
        (Y * a ^ (M - 30) * X) =
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r,rankRels n i)) (a ^ M) := by
    rw [map_mul,map_mul,hYeq,hXeq,← map_mul,← map_mul,← pow_add,← pow_add]
    rw [show 15 + (M - 30) + 15 = M by omega]
  have hcan:Ar108 n r (a ^ M) = Y * a ^ (M - 30) * X := by
    have hc := (((qO r le_rfl)).classify _ _).mpr zdR.symm
    exact hc.trans (((qO r le_rfl)).fixed _ hmem)
  rw [hcan,FreeGroup.toWord_mul,FreeGroup.toWord_mul,
    bl1902 a hcyc (M - 30),
    FreeGroup.IsReduced.reduce_eq hred.left_of_append,
    hred.reduce_eq]
theorem bl121 (m n:ℕ)
    {zC:ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)} (hm:2 ≤ m) (hn:Odd n)
    (zF:557 ≤ n) (r:ℕ) (qO:∀ j,j ≤ r → Ar38 m n j zC) (a:FreeGroup (Fin m)) (ha:IsPrimitive a)
    (hcyc:FreeGroup.IsCyclicallyReduced a.toWord)
    (hnot:a ^ n ∉ (⋃ i ≤ r,rankRels n i))
    (hocc:∃ A ∈ canonicalWords n r,
      (List.replicate 15 a.toWord).flatten <:+: A.toWord) :
    ∃ Y X:FreeGroup (Fin m),∀ M,60 ≤ M →
      (Ar108 n r (a ^ M)).toWord =
        Y.toWord ++ (List.replicate (M - 30) a.toWord).flatten ++ X.toWord := by
  obtain ⟨Y,X,_,_,_,_,v7⟩ :=
    bl124 m n hm hn zF r qO a ha hcyc hnot hocc
  exact ⟨Y,X,v7⟩
end ART
namespace ART
theorem bl1806 {α:Type*} (L:List α) (k:ℕ) :
    ((List.replicate k L).flatten).rotate 1 =
      (List.replicate k (L.rotate 1)).flatten := by
  cases k with
  | zero => simp only [List.replicate_zero,List.flatten_nil,List.rotate_nil]
  | succ k =>
    cases L with
    | nil => simp only [List.flatten_replicate_nil,List.rotate_nil]
    | cons a L =>
      have hrot:(a :: L).rotate 1 = L ++ [a] := by
        rw [List.rotate_cons_succ,List.rotate_zero]
      rw [hrot,List.replicate_succ,List.flatten_cons,List.cons_append,
        List.rotate_cons_succ,List.rotate_zero]
      have ZsG:L ++ (List.replicate k (a :: L)).flatten =
          (List.replicate k (L ++ [a])).flatten ++ L :=
        bl58 [a] L k
      rw [ZsG]
      simp only [List.replicate_succ',List.flatten_append,List.flatten_singleton,
        List.append_assoc]
theorem bl1804 {α:Type*} (L:List α) (k i:ℕ) :
    ((List.replicate k L).flatten).rotate i =
      (List.replicate k (L.rotate i)).flatten := by
  induction i generalizing L with
  | zero => simp only [List.rotate_zero]
  | succ i ih =>
    rw [← List.rotate_rotate _ i 1,ih,bl1806,List.rotate_rotate]
theorem bl1805 {α:Type*} (L:List α) (i:ℕ) :
    L.rotate i <:+: L ++ L := by
  let P := L.take (i % L.length)
  let Q := L.drop (i % L.length)
  have hcut:P ++ Q = L := List.take_append_drop _ _
  have hrot:L.rotate i = Q ++ P := List.rotate_eq_drop_append_take_mod
  refine ⟨P,Q,?_⟩
  rw [hrot]
  calc
    _ = (P ++ Q) ++ (P ++ Q) := by simp only [List.append_assoc]
    _ = _ := by rw [hcut]
theorem invRev_rotate {α:Type*} (L:List (α × Bool)) (i:ℕ) :
    FreeGroup.invRev (L.rotate i) =
      (FreeGroup.invRev L).rotate (L.length - i % L.length) := by
  simp only [FreeGroup.invRev,List.map_rotate,List.reverse_rotate,List.length_map]
theorem bl1143 {α:Type*} [DecidableEq α]
    (a:FreeGroup α) (ha:FreeGroup.IsCyclicallyReduced a.toWord) (N i:ℕ) :
    (FreeGroup.mk (a.toWord.rotate i)) ^ N = FreeGroup.mk ((a ^ N).toWord.rotate i) := by
  rw [FreeGroup.pow_mk,bl1902 a ha N,bl1804]
end ART
namespace ART
theorem bl905 {m:ℕ} {a b:FreeGroup (Fin m)}
    (hb:IsPrimitive b) (hba:Ar9 b a) :
    b.toWord.length < a.toWord.length := by
  obtain ⟨i,hsub⟩ := (bl840 b a).mp hba
  have hlen := hsub.length_le
  simp only [List.length_rotate,List.length_flatten,List.map_replicate,
    List.sum_replicate,nsmul_eq_mul,Nat.cast_id] at hlen
  have hpos:0 < b.toWord.length := List.length_pos_iff.mpr
    (fun h => hb.ne_one (FreeGroup.toWord_eq_nil_iff.mp h))
  omega
theorem bl744 {m:ℕ} (a:FreeGroup (Fin m)) :
    {b | IsPrimitive b ∧ Ar9 b a}.Finite := by
  apply (bl745 (α := Fin m) a.toWord.length).subset
  intro b hb
  exact (bl905 hb.1 hb.2).le
theorem Ar9.power_isInfix_double {m:ℕ}
    {a b:FreeGroup (Fin m)} (hba:Ar9 b a) :
    (List.replicate 15 b.toWord).flatten <:+: a.toWord ++ a.toWord := by
  obtain ⟨i,hsub⟩ := (bl840 b a).mp hba
  let P := a.toWord.take (i % a.toWord.length)
  let Q := a.toWord.drop (i % a.toWord.length)
  have Q8:P ++ Q = a.toWord := List.take_append_drop _ _
  have hrot:a.toWord.rotate i = Q ++ P := List.rotate_eq_drop_append_take_mod
  have Ziy:a.toWord.rotate i <:+: a.toWord ++ a.toWord := by
    refine ⟨P,Q,?_⟩
    rw [hrot]
    calc
      _ = (P ++ Q) ++ (P ++ Q) := by simp only [List.append_assoc]
      _ = _ := by rw [Q8]
  exact hsub.trans Ziy
theorem bl1149 {m:ℕ}
    {a b:FreeGroup (Fin m)} {W:List (Fin m × Bool)} (hba:Ar9 b a)
    (ha:(List.replicate 15 a.toWord).flatten <:+: W) :
    (List.replicate 15 b.toWord).flatten <:+: W := by
  have htwo:a.toWord ++ a.toWord <+: (List.replicate 15 a.toWord).flatten := by
    have heq:(List.replicate 2 a.toWord).flatten = a.toWord ++ a.toWord := by
      simp only [List.replicate_succ,List.replicate_zero,List.flatten_cons,
        List.flatten_nil,List.append_nil]
    have hp := bl756 a.toWord (show 2 ≤ 15 by omega)
    rw [heq] at hp
    exact hp
  exact (hba.power_isInfix_double.trans htwo.isInfix).trans ha
theorem bl1148 {m:ℕ}
    {a b A:FreeGroup (Fin m)} (hba:Ar9 b a)
    (ha:(List.replicate 15 a.toWord).flatten <:+: A.toWord) :
    (List.replicate 15 b.toWord).flatten <:+: A.toWord :=
  bl1149 hba ha
theorem Ar9.trans {m:ℕ} {a b c:FreeGroup (Fin m)}
    (hcb:Ar9 c b) (hba:Ar9 b a) :
    Ar9 c a := by
  obtain ⟨i,hocc⟩ := (bl840 b a).mp hba
  exact (bl840 c a).mpr
    ⟨i,bl1149 hcb hocc⟩
theorem Ar9.inv {m:ℕ} {a b:FreeGroup (Fin m)}
    (hba:Ar9 b a):Ar9 b⁻¹ a⁻¹ := by
  obtain ⟨i,hocc⟩ := (bl840 b a).mp hba
  apply (bl840 b⁻¹ a⁻¹).mpr
  refine ⟨a.toWord.length - i % a.toWord.length,?_⟩
  simpa only [bl818,invRev_rotate,FreeGroup.toWord_inv] using
    invRev_isInfix hocc
theorem Ar9.of_rotate_ambient {m:ℕ} {a b:FreeGroup (Fin m)}
    (Vd:FreeGroup.IsCyclicallyReduced a.toWord) (j:ℕ)
    (hba:Ar9 b (FreeGroup.mk (a.toWord.rotate j))) :
    Ar9 b a := by
  obtain ⟨i,hocc⟩ := (bl840 b (FreeGroup.mk (a.toWord.rotate j))).mp hba
  have ZH:(FreeGroup.mk (a.toWord.rotate j)).toWord = a.toWord.rotate j := by
    rw [FreeGroup.toWord_mk,(bl191 a.toWord Vd j).isReduced.reduce_eq]
  rw [ZH,List.rotate_rotate] at hocc
  exact (bl840 b a).mpr ⟨j + i,hocc⟩
theorem bl841 {m:ℕ}
    {a b:FreeGroup (Fin m)} (N:ℕ)
    (hsub:(List.replicate 15 a.toWord).flatten <:+: (List.replicate N b.toWord).flatten)
    (hlen:(List.replicate 15 a.toWord).flatten.length ≤ b.toWord.length) :
    Ar9 a b := by
  obtain ⟨P,Q,hcut,hpre⟩ := bl268 b.toWord
    (List.replicate 15 a.toWord).flatten N hsub
  have vN:Q ++ P <+: (List.replicate (N + 1) (Q ++ P)).flatten := by
    simpa only [List.replicate_succ,List.replicate_zero,List.flatten_cons,
      List.flatten_nil,List.append_nil] using
      bl756 (Q ++ P) (show 1 ≤ N + 1 by omega)
  have zbL:(List.replicate 15 a.toWord).flatten.length ≤ (Q ++ P).length := by
    simpa only [hcut,List.length_append,Nat.add_comm] using hlen
  have zk1 := List.prefix_of_prefix_length_le hpre vN zbL
  apply (bl840 a b).mpr
  refine ⟨P.length,?_⟩
  rw [hcut,List.rotate_append_length_eq]
  exact zk1.isInfix
theorem Ar9.of_pow {m:ℕ} {a b:FreeGroup (Fin m)}
    {k:ℕ} (hsub:Ar9 (b ^ k) a)
    (zad:FreeGroup.IsCyclicallyReduced b.toWord) (hk:0 < k) :
    Ar9 b a := by
  obtain ⟨i,hocc⟩ := (bl840 (b ^ k) a).mp hsub
  rw [bl757 b zad k 15] at hocc
  exact (bl840 b a).mpr
    ⟨i,(bl756 b.toWord (show 15 ≤ k * 15 by omega)).isInfix.trans hocc⟩
theorem bl430 {m:ℕ} {a d:FreeGroup (Fin m)}
    (hd:d ≠ 1) (zA9:FreeGroup.IsCyclicallyReduced d.toWord)
    (hsub:Ar9 d a) :
    ∃ b:FreeGroup (Fin m),IsPrimitive b ∧ FreeGroup.IsCyclicallyReduced b.toWord ∧
      Ar9 b a := by
  obtain ⟨b,k,hb,hk,vF⟩ := bl431 d hd
  have zad := bl189 b k hk (vF ▸ zA9)
  rw [vF] at hsub
  exact ⟨b,hb,zad,hsub.of_pow zad hk⟩
theorem bl846 {m n i:ℕ}
    (a:FreeGroup (Fin m)) (ha:IsPrimitive a)
    (hnot:a ^ n ∉ (⋃ j ≤ i,rankRels n j))
    (hocc:∃ A ∈ canonicalWords n i,
      (List.replicate 15 a.toWord).flatten <:+: A.toWord) :
    Ar10 n i a := by
  obtain ⟨A,hA,hsub⟩ := hocc
  have htwo:a.toWord ++ a.toWord <+: (List.replicate 15 a.toWord).flatten := by
    have heq:(List.replicate 2 a.toWord).flatten = a.toWord ++ a.toWord := by
      simp only [List.replicate_succ,List.replicate_zero,List.flatten_cons,
        List.flatten_nil,List.append_nil]
    have hp := bl756 a.toWord (show 2 ≤ 15 by omega)
    rw [heq] at hp
    exact hp
  have hcyc := bl190 _ _ FreeGroup.isReduced_toWord
    (htwo.isInfix.trans hsub)
  by_cases hi:i = 0
  · subst i
    exact (bl848 n a).mpr hcyc
  · apply (bl847 n i (by omega) a).mpr
    exact ⟨hcyc,⟨A,hA,hsub⟩,a,1,ha,by omega,(pow_one a).symm,hnot⟩
theorem Ar10.subperiod {m n i:ℕ} {a b:FreeGroup (Fin m)}
    (ha:Ar10 n i a) (hb:IsPrimitive b)
    (hsub:Ar9 b a) (hnot:b ^ n ∉ (⋃ j ≤ i,rankRels n j)) :
    Ar10 n i b := by
  by_cases hi:i = 0
  · subst i
    obtain ⟨k,hocc⟩ := (bl840 b a).mp hsub
    have zmU := bl191 a.toWord ha.cyclicallyReduced k
    have htwo:b.toWord ++ b.toWord <+: (List.replicate 15 b.toWord).flatten := by
      have heq:(List.replicate 2 b.toWord).flatten = b.toWord ++ b.toWord := by
        simp only [List.replicate_succ,List.replicate_zero,List.flatten_cons,
          List.flatten_nil,List.append_nil]
      have hp := bl756 b.toWord (show 2 ≤ 15 by omega)
      rw [heq] at hp
      exact hp
    exact (bl848 n b).mpr
      (bl190 _ _ zmU.isReduced (htwo.isInfix.trans hocc))
  · obtain ⟨_,⟨A,hA,hocc⟩,_⟩ := (bl847 n i (by omega) a).mp ha
    exact bl846 b hb hnot
      ⟨A,hA,bl1148 hsub hocc⟩
theorem bl845 {m:ℕ} (n:ℕ)
    (a:FreeGroup (Fin m)) (ha:IsPrimitive a)
    (ZCI:∀ r,a ^ n ∉ rankRels n r)
    (hocc:∀ i,∃ A ∈ canonicalWords n i,
      (List.replicate 15 a.toWord).flatten <:+: A.toWord) :
    ∀ i,Ar10 n i a := by
  obtain ⟨A,_,hsub⟩ := hocc 0
  have htwo:a.toWord ++ a.toWord <+: (List.replicate 15 a.toWord).flatten := by
    have heq:(List.replicate 2 a.toWord).flatten = a.toWord ++ a.toWord := by
      simp only [List.replicate_succ,List.replicate_zero,List.flatten_cons,
        List.flatten_nil,List.append_nil]
    have hp := bl756 a.toWord (show 2 ≤ 15 by omega)
    rw [heq] at hp
    exact hp
  have hcyc := bl190 _ _ FreeGroup.isReduced_toWord
    (htwo.isInfix.trans hsub)
  intro i
  cases i with
  | zero => exact (bl848 n a).mpr hcyc
  | succ i =>
    apply (bl847 n (i + 1) (by omega) a).mpr
    refine ⟨hcyc,hocc (i + 1),a,1,ha,by omega,(pow_one a).symm,?_⟩
    intro zbZ
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp zbZ
    obtain ⟨_,haj⟩ := Set.mem_iUnion.mp hj
    exact ZCI j haj
theorem bl1142 {m:ℕ} (n R:ℕ) (hR:3 ≤ R)
    (a:FreeGroup (Fin m)) (ha:IsPrimitive a)
    (hcan:Ar10 n (R - 1) (a ^ n))
    (tP:∀ b,IsPrimitive b → Ar9 b a →
      ∃ r < R,b ^ n ∈ rankRels n r) :
    a ^ n ∈ rankRels n R := by
  have hn:0 < n := by
    by_contra hn
    have Ziz:n = 0 := by omega
    exact hcan.ne_one (by omega) (by rw [Ziz,pow_zero])
  apply (bl944 n R hn hR (a ^ n)).mpr
  refine ⟨a,ha,rfl,hcan,?_⟩
  intro b hb _ hba
  obtain ⟨r,hr,Zb1⟩ := tP b hb hba
  exact Set.mem_iUnion.mpr ⟨r,Set.mem_iUnion.mpr ⟨by omega,Zb1⟩⟩
end ART
namespace ART
theorem Ar10.pow_of_core (m n:ℕ)
    {zC:ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)} (hm:2 ≤ m) (hn:Odd n)
    (zF:557 ≤ n) (i:ℕ) (qO:Ar38 m n i zC)
    (a:FreeGroup (Fin m))
    (ha:Ar10 n i a) (k:ℕ) (hk:0 < k) :
    Ar10 n i (a ^ k) := by
  by_cases hi:i = 0
  · subst i
    rw [bl848] at ha ⊢
    rw [bl1902 a ha k]
    exact ha.flatten_replicate k
  · have hi:0 < i := Nat.pos_of_ne_zero hi
    obtain ⟨Vd,⟨A,hA,hocc⟩,b,l,hb,hl,vF,hnot⟩ :=
      (bl847 n i hi a).mp ha
    have zad:FreeGroup.IsCyclicallyReduced b.toWord :=
      bl189 b l hl (vF ▸ Vd)
    have z8u:FreeGroup.IsCyclicallyReduced (a ^ k).toWord := by
      rw [bl1902 a Vd k]
      exact Vd.flatten_replicate k
    have ZCJ:(List.replicate 15 a.toWord).flatten =
        (List.replicate (l * 15) b.toWord).flatten := by
      calc
        _ = (a ^ 15).toWord := (bl1902 a Vd 15).symm
        _ = (b ^ (l * 15)).toWord := by rw [vF,pow_mul]
        _ = _ := bl1902 b zad (l * 15)
    have zKW := bl756 b.toWord (show 15 ≤ l * 15 by omega)
    rw [← ZCJ] at zKW
    have jD:∃ B ∈ canonicalWords n i,
        (List.replicate 15 b.toWord).flatten <:+: B.toWord :=
      ⟨A,hA,zKW.isInfix.trans hocc⟩
    have hN:15 ≤ l * k * 15 := by
      have hpos := Nat.mul_pos hl hk
      omega
    obtain ⟨B,hB,ZHZ⟩ := bl238 m n hm hn zF i
      qO b hb zad
      hnot jD (l * k * 15) hN
    have ZoR:(List.replicate 15 (a ^ k).toWord).flatten =
        (List.replicate (l * k * 15) b.toWord).flatten := by
      calc
        _ = ((a ^ k) ^ 15).toWord :=
          (bl1902 (a ^ k) z8u 15).symm
        _ = (b ^ (l * k * 15)).toWord := by rw [vF,pow_mul,pow_mul]
        _ = _ := bl1902 b zad (l * k * 15)
    apply (bl847 n i hi (a ^ k)).mpr
    refine ⟨z8u,⟨B,hB,?_⟩,b,l * k,hb,Nat.mul_pos hl hk,?_,hnot⟩
    · rw [ZoR]
      exact ZHZ
    · rw [vF,pow_mul]
theorem Ar10.of_pow {m n i N:ℕ} {a:FreeGroup (Fin m)}
    (ha:Ar10 n i (a ^ N)) (hN:0 < N) :
    Ar10 n i a := by
  have Vd := bl189 a N hN ha.cyclicallyReduced
  by_cases hi:i = 0
  · subst i
    exact (bl848 n a).mpr Vd
  · have hi:0 < i := by omega
    obtain ⟨_,⟨A,hA,hocc⟩,b,l,hb,hl,hpow,hnot⟩ :=
      (bl847 n i hi (a ^ N)).mp ha
    have ZwX:a ≠ 1 := by
      intro Zix
      exact ha.ne_one hi (by rw [Zix,one_pow])
    obtain ⟨c,k,hc,hk,vF⟩ := bl431 a ZwX
    have zI0:c ^ (k * N) = b ^ l := by
      rw [pow_mul,← vF]
      exact hpow
    have hcb:c = b := hc.eq_of_pow_eq_pow hb (Nat.mul_pos hk hN) hl zI0
    rw [hcb] at vF
    have ZH:(List.replicate 15 (a ^ N).toWord).flatten =
        (List.replicate (N * 15) a.toWord).flatten :=
      bl757 a Vd N 15
    have Z4 := bl756 a.toWord (show 15 ≤ N * 15 by omega)
    rw [← ZH] at Z4
    apply (bl847 n i hi a).mpr
    exact ⟨Vd,⟨A,hA,Z4.isInfix.trans hocc⟩,b,k,hb,hk,vF,hnot⟩
theorem Ar10.mono_rank_of_core {m n r:ℕ}
    {zC:ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (qO:∀ j,j ≤ r → Ar38 m n j zC)
    {a:FreeGroup (Fin m)} (ha:Ar10 n r a) {i:ℕ} (hir:i ≤ r) :
    Ar10 n i a := by
  by_cases hi:i = 0
  · subst i
    exact (bl848 n a).mpr ha.cyclicallyReduced
  · have hi:0 < i := by omega
    have hr:0 < r := by omega
    obtain ⟨hcyc,⟨A,hA,hocc⟩,b,k,hb,hk,vF,hnot⟩ :=
      (bl847 n r hr a).mp ha
    apply (bl847 n i hi a).mpr
    refine ⟨hcyc,⟨A,bl101 qO i r hir le_rfl hA,hocc⟩,
      b,k,hb,hk,vF,?_⟩
    intro zbZ
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp zbZ
    obtain ⟨hji,hbj⟩ := Set.mem_iUnion.mp hj
    exact hnot (Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr ⟨hji.trans hir,hbj⟩⟩)
theorem Ar10.inv_of_core {m n i:ℕ}
    {zC:ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (qO:∀ j,j ≤ i → Ar38 m n j zC)
    {a:FreeGroup (Fin m)} (ha:Ar10 n i a) :
    Ar10 n i a⁻¹ := by
  by_cases hi:i = 0
  · subst i
    exact (bl848 n a⁻¹).mpr
      (bl188 a ha.cyclicallyReduced)
  · have hi:0 < i := by omega
    obtain ⟨Vd,⟨A,hA,hocc⟩,b,k,hb,hk,vF,hnot⟩ :=
      (bl847 n i hi a).mp ha
    have ZwY:(List.replicate 15 a⁻¹.toWord).flatten <:+: A⁻¹.toWord := by
      simpa only [bl818,FreeGroup.toWord_inv] using invRev_isInfix hocc
    apply (bl847 n i hi a⁻¹).mpr
    refine ⟨bl188 a Vd,
      ⟨A⁻¹,bl103 (qO i le_rfl) A hA,ZwY⟩,
      b⁻¹,k,hb.inv,hk,?_,bl826 qO b hnot⟩
    rw [vF,inv_pow]
theorem bl1807 {m n i:ℕ}
    {zC:ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (qO:∀ j,j ≤ i → Ar38 m n j zC)
    (a:FreeGroup (Fin m)) (Vd:FreeGroup.IsCyclicallyReduced a.toWord)
    (hnot:a ^ n ∉ (⋃ j ≤ i,rankRels n j)) (k:ℕ) :
    (FreeGroup.mk (a.toWord.rotate k)) ^ n ∉ (⋃ j ≤ i,rankRels n j) := by
  let c := FreeGroup.mk (a.toWord.rotate k)
  let L := (a ^ n).toWord
  have ZiA:FreeGroup.IsCyclicallyReduced L := by
    change FreeGroup.IsCyclicallyReduced (a ^ n).toWord
    rw [bl1902 a Vd n]
    exact Vd.flatten_replicate n
  have ZH:(c ^ n).toWord = L.rotate k := by
    rw [bl1143 a Vd n k,FreeGroup.toWord_mk,
      (bl191 L ZiA k).isReduced.reduce_eq]
  have g8:(L.rotate k).rotate (L.length - k % L.length) = L := by
    have h := (List.rotate_eq_iff (l := L) (l' := L.rotate k) (n := k)).mp rfl
    simpa only [List.length_rotate] using h.symm
  intro zbZ
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp zbZ
  obtain ⟨hji,hcj⟩ := Set.mem_iUnion.mp hj
  have zk3 := (qO j hji).rel_rotate (c ^ n) hcj (L.length - k % L.length)
  rw [ZH,g8] at zk3
  exact hnot (Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr ⟨hji,
    by simpa only [L,FreeGroup.mk_toWord] using zk3⟩⟩)
theorem Ar10.rotate_of_core (m n:ℕ)
    {zC:ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hm:2 ≤ m) (hn:Odd n) (zF:557 ≤ n) (i:ℕ)
    (qO:∀ j,j ≤ i → Ar38 m n j zC)
    {a:FreeGroup (Fin m)} (ha:Ar10 n i a) (k:ℕ) :
    Ar10 n i (FreeGroup.mk (a.toWord.rotate k)) := by
  have Vd := ha.cyclicallyReduced
  have zmU := bl191 a.toWord Vd k
  have zA2:(FreeGroup.mk (a.toWord.rotate k)).toWord = a.toWord.rotate k := by
    rw [FreeGroup.toWord_mk,zmU.isReduced.reduce_eq]
  by_cases hi:i = 0
  · subst i
    apply (bl848 n _).mpr
    rw [zA2]
    exact zmU
  · have hi:0 < i := by omega
    obtain ⟨_,_,b,l,hb,hl,vF,hnot⟩ :=
      (bl847 n i hi a).mp ha
    have zad := bl189 b l hl (vF ▸ Vd)
    have ZoS:FreeGroup.mk (a.toWord.rotate k) =
        (FreeGroup.mk (b.toWord.rotate k)) ^ l := by
      have h := bl1143 b zad l k
      rw [← vF] at h
      exact h.symm
    have ha₂ := Ar10.pow_of_core m n hm hn zF i (qO i le_rfl) a ha 2 (by omega)
    obtain ⟨_,⟨A,hA,hocc⟩,_⟩ := (bl847 n i hi (a ^ 2)).mp ha₂
    rw [bl757 a Vd 2 15] at hocc
    have ZiB:(List.replicate 15 (a.toWord.rotate k)).flatten <:+:
        (List.replicate 30 a.toWord).flatten := by
      have h := bl1805 (List.replicate 15 a.toWord).flatten k
      rw [bl1804] at h
      have htwo:(List.replicate 15 a.toWord).flatten ++ (List.replicate 15 a.toWord).flatten =
          (List.replicate 30 a.toWord).flatten := by
        rw [← List.flatten_append,← List.replicate_add]
      rw [htwo] at h
      exact h
    apply (bl847 n i hi _).mpr
    refine ⟨by rw [zA2]; exact zmU,
      ⟨A,hA,?_⟩,FreeGroup.mk (b.toWord.rotate k),l,hb.rotate k,hl,ZoS,
      bl1807 qO b zad hnot k⟩
    rw [zA2]
    exact ZiB.trans hocc
end ART
namespace ART
theorem bl186 {m:ℕ} (n r:ℕ)
    (hn:0 < n) (hr:0 < r) (a:FreeGroup (Fin m)) (ha:a ^ n ∈ rankRels n r) :
    Ar10 n (r - 1) a := by
  by_cases hr₁:r = 1
  · subst r
    exact (bl848 n a).mpr
      (bl1803 n 1 hn (by omega) a ha).2
  by_cases hr₂:r = 2
  · subst r
    obtain ⟨b,_,_,hpow,hcan,_⟩ := (bl946 n (a ^ n)).mp ha
    have hab:a = b := pow_left_injective (by omega:n ≠ 0) hpow
    subst b
    exact hcan.of_pow hn
  · exact (((bl1141 n r hn (by omega) a).mp ha).2.1).of_pow hn
theorem bl572 (m n:ℕ)
    {zC:ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hm:2 ≤ m) (hn:Odd n) (zF:557 ≤ n) (r:ℕ) (hr:3 ≤ r)
    (qO:Ar38 m n (r - 1) zC)
    (x:FreeGroup (Fin m)) (hx:IsPrimitive x)
    (hcan:Ar10 n (r - 1) x)
    (hnot:x ^ n ∉ (⋃ j ≤ r,rankRels n j)) :
    ∃ a:FreeGroup (Fin m),IsPrimitive a ∧ FreeGroup.IsCyclicallyReduced a.toWord ∧
      a ^ n ∈ rankRels n r ∧ Ar9 a x := by
  have zoO:0 < n := by omega
  suffices h:∀ L:ℕ,∀ x:FreeGroup (Fin m),x.toWord.length = L →
      IsPrimitive x → Ar10 n (r - 1) x →
      x ^ n ∉ (⋃ j ≤ r,rankRels n j) →
      ∃ a:FreeGroup (Fin m),IsPrimitive a ∧ FreeGroup.IsCyclicallyReduced a.toWord ∧
        a ^ n ∈ rankRels n r ∧ Ar9 a x by
    exact h x.toWord.length x rfl hx hcan hnot
  intro L
  induction L using Nat.strong_induction_on with
  | h L ih =>
    intro x hlen hx hcan hnot
    by_contra hno
    apply hnot
    refine Set.mem_iUnion.mpr ⟨r,Set.mem_iUnion.mpr ⟨le_rfl,?_⟩⟩
    apply (bl1141 n r zoO hr x).mpr
    refine ⟨hx,Ar10.pow_of_core m n hm hn zF (r - 1) qO x hcan n zoO,?_⟩
    intro b hb zad hsub
    by_cases z59:b ^ n ∈ (⋃ j ≤ r - 1,rankRels n j)
    · exact z59
    · apply False.elim
      have ZiC := hcan.subperiod hb hsub z59
      by_cases Zb1:b ^ n ∈ rankRels n r
      · exact hno ⟨b,hb,zad,Zb1,hsub⟩
      · have zxA:b ^ n ∉ (⋃ j ≤ r,rankRels n j) := by
          intro zbV
          obtain ⟨j,hj⟩ := Set.mem_iUnion.mp zbV
          obtain ⟨hjr,hbj⟩ := Set.mem_iUnion.mp hj
          rcases lt_or_eq_of_le hjr with hjlt | hjeq
          · exact z59 (Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr ⟨by omega,hbj⟩⟩)
          · exact Zb1 (by simpa only [hjeq] using hbj)
        have q5:b.toWord.length < L := by
          rw [← hlen]
          exact bl905 hb hsub
        obtain ⟨a,ha,Vd,ZiD,hab⟩ :=
          ih b.toWord.length q5 b rfl hb ZiC zxA
        exact hno ⟨a,ha,Vd,ZiD,hab.trans hsub⟩
theorem bl330 (m n:ℕ)
    {zC:ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hm:2 ≤ m) (hn:Odd n) (zF:557 ≤ n)
    (qO:Ar38 m n 1 zC)
    (x:FreeGroup (Fin m)) (hx:IsPrimitive x)
    (hcan:Ar10 n 1 x)
    (hnot:x ^ n ∉ (⋃ j ≤ 2,rankRels n j)) :
    ∃ a:FreeGroup (Fin m),IsPrimitive a ∧ FreeGroup.IsCyclicallyReduced a.toWord ∧
      (a ^ n ∈ rankRels n 1 ∨ a ^ n ∈ rankRels n 2) ∧ Ar9 a x := by
  have zoO:0 < n := by omega
  suffices h:∀ L:ℕ,∀ x:FreeGroup (Fin m),x.toWord.length = L →
      IsPrimitive x → Ar10 n 1 x →
      x ^ n ∉ (⋃ j ≤ 2,rankRels n j) →
      ∃ a:FreeGroup (Fin m),IsPrimitive a ∧ FreeGroup.IsCyclicallyReduced a.toWord ∧
        (a ^ n ∈ rankRels n 1 ∨ a ^ n ∈ rankRels n 2) ∧ Ar9 a x by
    exact h x.toWord.length x rfl hx hcan hnot
  intro L
  induction L using Nat.strong_induction_on with
  | h L ih =>
    intro x hlen hx hcan hnot
    have zBZ:0 < x.toWord.length := List.length_pos_iff.mpr
      (fun h => hx.ne_one (FreeGroup.toWord_eq_nil_iff.mp h))
    have gG:1 < x.toWord.length := by
      by_contra q5
      have ZH0:x.toWord.length = 1 := by omega
      exact hnot (Set.mem_iUnion.mpr ⟨1,Set.mem_iUnion.mpr ⟨by omega,
        (bl945 n (x ^ n)).mpr ⟨x,ZH0,rfl⟩⟩⟩)
    by_contra hno
    apply hnot
    refine Set.mem_iUnion.mpr ⟨2,Set.mem_iUnion.mpr ⟨le_rfl,?_⟩⟩
    apply (bl946 n (x ^ n)).mpr
    refine ⟨x,hx,gG,rfl,
      Ar10.pow_of_core m n hm hn zF 1 qO x hcan n zoO,?_⟩
    intro d zA9 hd hdx
    obtain ⟨b,hb,zad,hbx⟩ := bl430 hd zA9 hdx
    have zxA:b ^ n ∉ (⋃ j ≤ 2,rankRels n j) := by
      intro zbV
      obtain ⟨j,hj⟩ := Set.mem_iUnion.mp zbV
      obtain ⟨ZwZ,hbj⟩ := Set.mem_iUnion.mp hj
      have Zw0:j = 0 ∨ j = 1 ∨ j = 2 := by omega
      rcases Zw0 with hj0 | hj1 | hj2
      · subst j
        rw [relators_zero,Set.mem_singleton_iff] at hbj
        rcases pow_eq_one_iff.mp hbj with hb1 | hn0
        · exact hb.ne_one hb1
        · omega
      · exact hno ⟨b,hb,zad,Or.inl (by simpa only [hj1] using hbj),hbx⟩
      · exact hno ⟨b,hb,zad,Or.inr (by simpa only [hj2] using hbj),hbx⟩
    have hbnot₁:b ^ n ∉ (⋃ j ≤ 1,rankRels n j) := by
      intro zbZ
      obtain ⟨j,hj⟩ := Set.mem_iUnion.mp zbZ
      obtain ⟨ZwZ,hbj⟩ := Set.mem_iUnion.mp hj
      exact zxA (Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr ⟨by omega,hbj⟩⟩)
    have ZiC := hcan.subperiod hb hbx hbnot₁
    have q5:b.toWord.length < L := by
      rw [← hlen]
      exact bl905 hb hbx
    obtain ⟨a,ha,Vd,ZiD,hab⟩ :=
      ih b.toWord.length q5 b rfl hb ZiC zxA
    exact hno ⟨a,ha,Vd,ZiD,hab.trans hbx⟩
end ART
namespace ART
theorem bl1782 {m:ℕ} (n r:ℕ) (hn:0 < n) (hr:0 < r)
    {zC:ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (qO:∀ j,j ≤ r - 1 → Ar38 m n j zC)
    (x:FreeGroup (Fin m)) (hx:x ∈ rankRels n r):x⁻¹ ∈ rankRels n r := by
  by_cases hr₁:r = 1
  · subst r
    obtain ⟨a,hlen,hpow⟩ := (bl945 n x).mp hx
    apply (bl945 n x⁻¹).mpr
    refine ⟨a⁻¹,?_,?_⟩
    · simpa only [FreeGroup.toWord_inv,FreeGroup.invRev_length] using hlen
    · rw [hpow,inv_pow]
  by_cases hr₂:r = 2
  · subst r
    obtain ⟨a,ha,hlen,hpow,hcan,tP⟩ := (bl946 n x).mp hx
    apply (bl946 n x⁻¹).mpr
    refine ⟨a⁻¹,ha.inv,?_,?_,hcan.inv_of_core qO,?_⟩
    · simpa only [FreeGroup.toWord_inv,FreeGroup.invRev_length] using hlen
    · rw [hpow,inv_pow]
    · intro b zad Zw1 hsub
      have zrx:Ar9 b⁻¹ a := by simpa only [inv_inv] using hsub.inv
      exact tP b⁻¹ (bl188 b zad) (inv_ne_one.mpr Zw1) zrx
  · obtain ⟨a,ha,hpow,hcan,tP⟩ := (bl944 n r hn (by omega) x).mp hx
    apply (bl944 n r hn (by omega) x⁻¹).mpr
    refine ⟨a⁻¹,ha.inv,?_,hcan.inv_of_core qO,?_⟩
    · rw [hpow,inv_pow]
    · intro b hb zad hsub
      have zrx:Ar9 b⁻¹ a := by simpa only [inv_inv] using hsub.inv
      have zbZ := tP b⁻¹ hb.inv (bl188 b zad) zrx
      obtain ⟨j,hj⟩ := Set.mem_iUnion.mp zbZ
      obtain ⟨hjr,hbj⟩ := Set.mem_iUnion.mp hj
      have zGH := (qO j hjr).rel_inv (b⁻¹ ^ n) hbj
      rw [inv_pow,inv_inv] at zGH
      exact Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr ⟨hjr,zGH⟩⟩
theorem bl1783 (m n:ℕ) (hm:2 ≤ m) (hn:Odd n)
    (zF:557 ≤ n) (r:ℕ) (hr:0 < r)
    {zC:ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (qO:∀ j,j ≤ r - 1 → Ar38 m n j zC)
    (x:FreeGroup (Fin m)) (hx:x ∈ rankRels n r) (k:ℕ) :
    FreeGroup.mk (x.toWord.rotate k) ∈ rankRels n r := by
  have zoO:0 < n := by omega
  have ZiE (a:FreeGroup (Fin m)) (Vd:FreeGroup.IsCyclicallyReduced a.toWord) :
      (FreeGroup.mk (a.toWord.rotate k)).toWord.length = a.toWord.length := by
    rw [FreeGroup.toWord_mk,(bl191 a.toWord Vd k).isReduced.reduce_eq,
      List.length_rotate]
  by_cases hr₁:r = 1
  · subst r
    obtain ⟨a,hlen,hpow⟩ := (bl945 n x).mp hx
    have Vd:FreeGroup.IsCyclicallyReduced a.toWord := by
      obtain ⟨c,hc⟩ := List.length_eq_one_iff.mp hlen
      rw [hc]
      exact FreeGroup.IsCyclicallyReduced.singleton
    have zAi := bl1143 a Vd n k
    rw [← hpow] at zAi
    exact (bl945 n _).mpr
      ⟨FreeGroup.mk (a.toWord.rotate k),(ZiE a Vd).trans hlen,zAi.symm⟩
  by_cases hr₂:r = 2
  · subst r
    obtain ⟨a,ha,hlen,hpow,hcan,tP⟩ := (bl946 n x).mp hx
    have Vd := bl189 a n zoO (hpow ▸ hcan.cyclicallyReduced)
    have zAi := bl1143 a Vd n k
    rw [← hpow] at zAi
    apply (bl946 n _).mpr
    refine ⟨FreeGroup.mk (a.toWord.rotate k),ha.rotate k,?_,zAi.symm,
      Ar10.rotate_of_core m n hm hn zF 1 qO hcan k,?_⟩
    · rw [ZiE a Vd]
      exact hlen
    · intro b zad Zw1 hsub
      exact tP b zad Zw1 (hsub.of_rotate_ambient Vd k)
  · obtain ⟨a,ha,hpow,hcan,tP⟩ := (bl944 n r zoO (by omega) x).mp hx
    have Vd := bl189 a n zoO (hpow ▸ hcan.cyclicallyReduced)
    have zAi := bl1143 a Vd n k
    rw [← hpow] at zAi
    apply (bl944 n r zoO (by omega) _).mpr
    refine ⟨FreeGroup.mk (a.toWord.rotate k),ha.rotate k,zAi.symm,
      Ar10.rotate_of_core m n hm hn zF (r - 1) qO hcan k,?_⟩
    intro b hb zad hsub
    exact tP b hb zad (hsub.of_rotate_ambient Vd k)
end ART
namespace ART
private structure Ar37 (m n r:ℕ)
    (zC:ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)):Prop extends
      RankHypotheses m n r zC where
  pf_rankOne_sides:1 ≤ r → ∀ A ∈ canonicalWords n 1,∀ B ∈ canonicalWords n 1,
    let (_,_,_,d₁,d₂,_) := zC 1 A B
    (d₁ = 1 ∨ ∃ a:FreeGroup (Fin m),∃ k:ℕ,a.toWord.length = 1 ∧ d₁ = a ^ k) ∧
    (d₂ = 1 ∨ ∃ a:FreeGroup (Fin m),∃ k:ℕ,a.toWord.length = 1 ∧ d₂ = a ^ k)
theorem Ar37.asRankHypotheses:type_of% @Ar37.toRankHypotheses := @Ar37.toRankHypotheses
theorem Ar37.rankOne_sides:type_of% @Ar37.pf_rankOne_sides := @Ar37.pf_rankOne_sides
theorem Ar37.build:type_of% @Ar37.mk := @Ar37.mk
theorem Ar37.congr_upto {m n r:ℕ}
    {f g:ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hfg:∀ i,i ≤ r → f i = g i) (h:Ar37 m n r f) :
    Ar37 m n r g := by
  refine { toRankHypotheses := h.toRankHypotheses.congr_upto hfg,pf_rankOne_sides := ?_ }
  intro hr A hA B hB
  simpa only [hfg 1 hr] using h.rankOne_sides hr A hA B hB
end ART
namespace ART
private structure Ar49 (m n r:ℕ):Prop where
  pf_image:canonicalWords (m := m) n r = Set.range (Ar108 n r)
  pf_nested:0 < r → canonicalWords (m := m) n r ⊆ canonicalWords n (r - 1)
  pf_immediate:0 < r → ∀ x ∈ canonicalWords (m := m) n (r - 1),
    ¬Ar5 n r ((n:ℚ) / 2 - 5 * 15 - 2) x → x ∈ canonicalWords n r
  pf_fixed:∀ x ∈ canonicalWords (m := m) n r,Ar108 n r x = x
  pf_inv:∀ x:FreeGroup (Fin m),Ar108 n r x⁻¹ = (Ar108 n r x)⁻¹
  pf_classify:∀ x y:FreeGroup (Fin m),
    Ar108 n r x = Ar108 n r y ↔
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r,rankRels n i)) x =
        QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r,rankRels n i)) y
  pf_subword_ne_one:∀ A ∈ canonicalWords (m := m) n r,∀ b:FreeGroup (Fin m),
    b ≠ 1 → b.toWord <:+: A.toWord → b ∉ Subgroup.normalClosure (⋃ i ≤ r,rankRels n i)
theorem Ar49.image:type_of% @Ar49.pf_image := @Ar49.pf_image
theorem Ar49.nested:type_of% @Ar49.pf_nested := @Ar49.pf_nested
theorem Ar49.immediate:type_of% @Ar49.pf_immediate := @Ar49.pf_immediate
theorem Ar49.fixed:type_of% @Ar49.pf_fixed := @Ar49.pf_fixed
theorem Ar49.inv:type_of% @Ar49.pf_inv := @Ar49.pf_inv
theorem Ar49.classify:type_of% @Ar49.pf_classify := @Ar49.pf_classify
theorem Ar49.subword_ne_one:type_of% @Ar49.pf_subword_ne_one := @Ar49.pf_subword_ne_one
theorem Ar49.build:type_of% @Ar49.mk := @Ar49.mk
private structure Ar40 (m n r:ℕ)
    (zC:ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)):Prop where
  pf_triangle:∀ A ∈ canonicalWords (m := m) n r,∀ B ∈ canonicalWords n r,
    let (p,q,X,d₁,d₂,d₃) := zC r A B
    Ar85 n r A B p q X d₁ d₂ d₃ ∧
      (0 < r →
        let (p₀,q₀,X₀,e₁,e₂,e₃) := zC (r - 1) A B
        X = X₀ ∧ p.toWord <+: p₀.toWord ∧ q.toWord <:+ q₀.toWord ∧
          (d₁ = e₁ → d₂ = e₂ → d₃ = e₃))
  pf_extend:∀ a:FreeGroup (Fin m),IsPrimitive a →
    a ^ n ∉ (⋃ i ≤ r,rankRels n i) → ∀ L₁ R₁ L₂ R₂:FreeGroup (Fin m),
      FreeGroup.IsReduced (L₁.toWord ++ (List.replicate 15 a.toWord).flatten ++ R₁.toWord) →
      FreeGroup.IsReduced (L₂.toWord ++ (List.replicate 15 a.toWord).flatten ++ R₂.toWord) →
      L₁ * a ^ 15 * R₁ ∈ canonicalWords n r → L₂ * a ^ 15 * R₂ ∈ canonicalWords n r →
      ∀ N,15 ≤ N → L₁ * a ^ N * R₂ ∈ canonicalWords n r ∧
        FreeGroup.IsReduced (L₁.toWord ++ (List.replicate N a.toWord).flatten ++ R₂.toWord)
  pf_prefix_triangle:∀ A ∈ canonicalWords (m := m) n r,∀ a:FreeGroup (Fin m),
    a.toWord <+: A.toWord → ∃ p d₁ d₃:FreeGroup (Fin m),
      Ar7 n r d₁ 1 d₃ ∧ a.toWord = p.toWord ++ d₁.toWord ∧
      (Ar108 n r a).toWord = p.toWord ++ d₃.toWord
theorem Ar40.triangle:type_of% @Ar40.pf_triangle := @Ar40.pf_triangle
theorem Ar40.extend:type_of% @Ar40.pf_extend := @Ar40.pf_extend
theorem Ar40.prefix_triangle:type_of% @Ar40.pf_prefix_triangle := @Ar40.pf_prefix_triangle
theorem Ar40.build:type_of% @Ar40.mk := @Ar40.mk
end ART
namespace ART
theorem bl806 {α:Type*} (X Y V:List α) (p q:ℕ)
    (hX:∀ u,u <:+: X → u <:+: V → u.length < p)
    (hY:∀ u,u <:+: Y → u <:+: V → u.length < q)
    (u:List α) (ZH:u <:+: X ++ Y) (hV:u <:+: V) :
    u.length < p + q := by
  rcases List.infix_append_iff.mp ZH with hx | hy | jw
  · exact (hX u hx hV).trans_le (Nat.le_add_right p q)
  · exact (hY u hy hV).trans_le (Nat.le_add_left q p)
  · obtain ⟨u₁,u₂,vI,h₁,h₂⟩ := jw
    have hu₁:u₁ <:+: V := by
      rw [vI] at hV
      exact List.infix_append_left.trans hV
    have hu₂:u₂ <:+: V := by
      rw [vI] at hV
      exact List.infix_append_right.trans hV
    have hlen₁ := hX u₁ h₁.isInfix hu₁
    have hlen₂ := hY u₂ h₂.isInfix hu₂
    rw [vI,List.length_append]
    omega
theorem bl1106 {α:Type*} (a X Y Z:List α)
    (p q s k:ℕ)
    (hX:¬(List.replicate p a).flatten <:+: X)
    (hY:¬(List.replicate q a).flatten <:+: Y)
    (hZ:¬(List.replicate s a).flatten <:+: Z)
    (u:List α) (ZH:u <:+: X ++ Y ++ Z)
    (hu:u <:+: (List.replicate k a).flatten) :
    u.length < ((p + 1) + (q + 1) + (s + 1)) * a.length := by
  have zF (W:List α) (t:ℕ) (hW:¬(List.replicate t a).flatten <:+: W)
      (v:List α) (hvW:v <:+: W) (hvp:v <:+: (List.replicate k a).flatten) :
      v.length < (t + 1) * a.length := by
    by_contra hlen
    exact hW ((bl1790 a t k v hvp (le_of_not_gt hlen)).trans hvW)
  have hXY (v:List α) (hv:v <:+: X ++ Y)
      (hvp:v <:+: (List.replicate k a).flatten) :
      v.length < (p + 1) * a.length + (q + 1) * a.length :=
    bl806 X Y _ _ _ (zF X p hX) (zF Y q hY) v hv hvp
  have Kh := bl806 (X ++ Y) Z _ _ _ hXY (zF Z s hZ) u ZH hu
  simpa only [Nat.add_mul] using Kh
theorem bl420 {α:Type*}
    (b v L R E F:List α) (hb:b ≠ [])
    (v7:∀ B:ℕ,∃ K N:ℕ,B ≤ K ∧
      L ++ (List.replicate K b).flatten ++ R = E ++ (List.replicate N v).flatten ++ F)
    (q:ℕ):∃ N:ℕ,(List.replicate q b).flatten <:+: (List.replicate N v).flatten := by
  classical
  by_contra hnot
  have hno:∀ N:ℕ,¬(List.replicate q b).flatten <:+: (List.replicate N v).flatten := by
    simpa only [not_exists] using hnot
  let B := (E.length + 1) + (q + 1) * b.length + (F.length + 1)
  obtain ⟨K,N,hK,heq⟩ := v7 B
  let Z := (List.replicate K b).flatten
  have hE (u:List α) (hu:u <:+: E) (_hz:u <:+: Z):u.length < E.length + 1 :=
    Nat.lt_succ_of_le hu.length_le
  have hF (u:List α) (hu:u <:+: F) (_hz:u <:+: Z):u.length < F.length + 1 :=
    Nat.lt_succ_of_le hu.length_le
  have hV (u:List α) (hu:u <:+: (List.replicate N v).flatten) (hz:u <:+: Z) :
      u.length < (q + 1) * b.length := by
    by_contra hlen
    exact hno N ((bl1790 b q K u hz (le_of_not_gt hlen)).trans hu)
  have hEV (u:List α) (hu:u <:+: E ++ (List.replicate N v).flatten) (hz:u <:+: Z) :
      u.length < (E.length + 1) + (q + 1) * b.length :=
    bl806 E (List.replicate N v).flatten Z _ _ hE hV u hu hz
  have ziG:Z <:+: E ++ (List.replicate N v).flatten ++ F := ⟨L,R,heq⟩
  have Kh := bl806 (E ++ (List.replicate N v).flatten) F Z _ _
    hEV hF Z ziG (List.infix_refl _)
  have hlen:Z.length = K * b.length := by
    simp only [Z,List.length_flatten,List.map_replicate,List.sum_replicate,
      nsmul_eq_mul,Nat.cast_id]
  have hpos:1 ≤ b.length := List.length_pos_iff.mpr hb
  have hmul:K ≤ K * b.length := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left K hpos
  change Z.length < B at Kh
  omega
end ART
namespace ART
theorem bl201 {α:Type*} [DecidableEq α]
    (b:FreeGroup α) (u:List (α × Bool)) (N M:ℕ)
    (hu:u <:+: (List.replicate N b.toWord).flatten)
    (hinv:FreeGroup.invRev u <:+: (List.replicate M b.toWord).flatten)
    (hlen:b.toWord.length ≤ u.length):b = 1 := by
  have z02:u <:+: (List.replicate M b⁻¹.toWord).flatten := by
    simpa only [bl818,FreeGroup.invRev_invRev,FreeGroup.toWord_inv] using
      invRev_isInfix hinv
  obtain ⟨P,Q,hb,hp⟩ := bl269 b.toWord u N hu hlen
  obtain ⟨R,S,zGH,Zq1⟩ := bl269 b⁻¹.toWord u M z02
    (by simpa only [FreeGroup.toWord_inv,FreeGroup.invRev_length] using hlen)
  have zDQ:(Q ++ P).length = (S ++ R).length := by
    have hlen₁ := congrArg List.length hb
    have hlen₂ := congrArg List.length zGH
    simp only [List.length_append,FreeGroup.toWord_inv,FreeGroup.invRev_length] at hlen₁ hlen₂ ⊢
    omega
  have heq:Q ++ P = S ++ R :=
    (List.prefix_of_prefix_length_le hp Zq1 zDQ.le).eq_of_length zDQ
  have hrot:b.toWord.rotate P.length = Q ++ P := by rw [hb,List.rotate_append_length_eq]
  have Zw2:b⁻¹.toWord.rotate R.length = S ++ R := by rw [zGH,List.rotate_append_length_eq]
  have Tk:IsConj b (FreeGroup.mk (Q ++ P)) := by
    simpa only [hrot,FreeGroup.mk_toWord] using bl956 b.toWord P.length
  have ZoT:IsConj b⁻¹ (FreeGroup.mk (S ++ R)) := by
    simpa only [Zw2,FreeGroup.mk_toWord] using bl956 b⁻¹.toWord R.length
  rw [heq] at Tk
  exact bl202 b (Tk.trans ZoT.symm)
theorem bl175 {α:Type*} [DecidableEq α]
    (b:FreeGroup α) (hb:b ≠ 1) (T S:List (α × Bool)) (K:ℕ) :
    (FreeGroup.reduceCyclically.conjugator
      (T ++ (List.replicate K b.toWord).flatten ++ S)).length <
        max T.length S.length + b.toWord.length := by
  let W := T ++ (List.replicate K b.toWord).flatten ++ S
  let P := FreeGroup.reduceCyclically.conjugator W
  let C := FreeGroup.reduceCyclically W
  have Q8:P ++ C ++ FreeGroup.invRev P = W :=
    FreeGroup.reduceCyclically.conj_conjugator_reduceCyclically W
  have zqg:0 < b.toWord.length := List.length_pos_iff.mpr
    (fun h => hb (FreeGroup.toWord_eq_nil_iff.mp h))
  change P.length < max T.length S.length + b.toWord.length
  by_contra qQ
  have hlong':max T.length S.length + b.toWord.length ≤ P.length := le_of_not_gt qQ
  have Zeq:T.length ≤ P.length := by
    have hmax := le_max_left T.length S.length
    omega
  have ZdI:S.length ≤ (FreeGroup.invRev P).length := by
    rw [FreeGroup.invRev_length]
    have hmax := le_max_right T.length S.length
    omega
  have zpC:P <+: W := ⟨C ++ FreeGroup.invRev P,by simpa only [List.append_assoc] using Q8⟩
  have ZoU:FreeGroup.invRev P <:+ W := ⟨P ++ C,Q8⟩
  have ZoV:T <+: W := ⟨(List.replicate K b.toWord).flatten ++ S,by
    dsimp only [W]; simp only [List.append_assoc]⟩
  have ZoW:S <:+ W := ⟨T ++ (List.replicate K b.toWord).flatten,rfl⟩
  obtain ⟨L,hP⟩ := List.prefix_of_prefix_length_le ZoV zpC Zeq
  obtain ⟨R,zTU⟩ := List.suffix_of_suffix_length_le ZoW ZoU ZdI
  have v9:(List.replicate K b.toWord).flatten = L ++ C ++ R := by
    apply List.append_cancel_left (as := T)
    apply List.append_cancel_right (bs := S)
    have heq := Q8
    rw [← zTU,← hP] at heq
    simpa only [W,List.append_assoc] using heq.symm
  have zjz:b.toWord.length ≤ L.length := by
    have h := congrArg List.length hP
    simp only [List.length_append] at h
    have hmax := le_max_left T.length S.length
    omega
  have zA8:b.toWord.length ≤ R.length := by
    have h := congrArg List.length zTU
    simp only [List.length_append,FreeGroup.invRev_length] at h
    have hmax := le_max_right T.length S.length
    omega
  have ZH1:R <+: FreeGroup.invRev P := ⟨S,zTU⟩
  have ZoX:FreeGroup.invRev L <+: FreeGroup.invRev P := by
    rw [← hP,FreeGroup.invRev_append]
    exact List.prefix_append _ _
  let u := R.take b.toWord.length
  have zDN:u.length = b.toWord.length := by
    dsimp only [u]
    rw [List.length_take,Nat.min_eq_left zA8]
  have ZqJ:u <+: R := List.take_prefix _ _
  have ZiF:u <+: FreeGroup.invRev L :=
    List.prefix_of_prefix_length_le (ZqJ.trans ZH1) ZoX
      (by rw [zDN,FreeGroup.invRev_length]; exact zjz)
  have ZCK:FreeGroup.invRev u <:+ L := by
    simpa only [FreeGroup.invRev_invRev] using bl820 ZiF
  have ZH2:R <:+: (List.replicate K b.toWord).flatten :=
    ⟨L ++ C,[],by simpa only [List.append_nil] using v9.symm⟩
  have ZH3:L <:+: (List.replicate K b.toWord).flatten :=
    ⟨[],C ++ R,by simpa only [List.nil_append,List.append_assoc] using v9.symm⟩
  exact hb (bl201 b u K K
    (ZqJ.isInfix.trans ZH2) (ZCK.isInfix.trans ZH3) zDN.ge)
theorem bl1792 {α:Type*} [DecidableEq α]
    (b:FreeGroup α) (hb:b ≠ 1) (T S:List (α × Bool)) (K:ℕ)
    (qG:2 * (max T.length S.length + b.toWord.length) + 4 * b.toWord.length ≤
      K * b.toWord.length) :
    (List.replicate 3 b.toWord).flatten <:+:
      FreeGroup.reduceCyclically (T ++ (List.replicate K b.toWord).flatten ++ S) := by
  let Z := (List.replicate K b.toWord).flatten
  let W := T ++ Z ++ S
  let P := FreeGroup.reduceCyclically.conjugator W
  let C := FreeGroup.reduceCyclically W
  let B := max T.length S.length + b.toWord.length
  have Q8:P ++ C ++ FreeGroup.invRev P = W :=
    FreeGroup.reduceCyclically.conj_conjugator_reduceCyclically W
  have zeu:P.length < B := bl175 b hb T S K
  have ZoY:(FreeGroup.invRev P).length < B := by
    rw [FreeGroup.invRev_length]; exact zeu
  by_contra hno
  have zMs (u:List (α × Bool)) (hu:u <:+: P) (_hz:u <:+: Z):u.length < B :=
    hu.length_le.trans_lt zeu
  have Zb6 (u:List (α × Bool)) (hu:u <:+: FreeGroup.invRev P)
      (_hz:u <:+: Z):u.length < B := hu.length_le.trans_lt ZoY
  have z2p (u:List (α × Bool)) (hu:u <:+: C) (hz:u <:+: Z) :
      u.length < 4 * b.toWord.length := by
    by_contra hlen
    exact hno ((bl1790 b.toWord 3 K u hz (le_of_not_gt hlen)).trans hu)
  have hPC (u:List (α × Bool)) (hu:u <:+: P ++ C) (hz:u <:+: Z) :
      u.length < B + 4 * b.toWord.length :=
    bl806 P C Z B (4 * b.toWord.length) zMs z2p u hu hz
  have ziG:Z <:+: (P ++ C) ++ FreeGroup.invRev P :=
    ⟨T,S,Q8.symm⟩
  have Kh := bl806 (P ++ C) (FreeGroup.invRev P) Z
    (B + 4 * b.toWord.length) B hPC Zb6 Z ziG (List.infix_refl _)
  have zW9:Z.length = K * b.toWord.length := by
    simp only [Z,List.length_flatten,List.map_replicate,List.sum_replicate,
      nsmul_eq_mul,Nat.cast_id]
  rw [zW9] at Kh
  dsimp only [B] at Kh
  omega
end ART
namespace ART.RankOneQuotient
theorem bl270 {G:Type*} [Group G] (n:ℕ) (g:G) (hg:g ^ n = 1) :
    ∃ f:Multiplicative (ZMod n) →* G,f (Multiplicative.ofAdd 1) = g := by
  let fZ:ℤ →+ Additive G := zmultiplesHom (Additive G) (Additive.ofMul g)
  have hz:fZ n = 0 := by
    change g ^ (n:ℤ) = 1
    rw [zpow_natCast]
    exact hg
  let fN:ZMod n →+ Additive G := ZMod.lift n ⟨fZ,hz⟩
  refine ⟨fN.toMultiplicativeLeft,?_⟩
  change (ZMod.lift n ⟨fZ,hz⟩ (1:ZMod n)).toMul = g
  simpa only [Int.cast_one,fZ,zmultiplesHom_apply,one_zsmul,toMul_ofMul] using
    congrArg Additive.toMul (ZMod.lift_coe n ⟨fZ,hz⟩ 1)
theorem bl1068 (n:ℕ) (k:ℤ) :
    Multiplicative.ofAdd (k:ZMod n) = (Multiplicative.ofAdd (1:ZMod n)) ^ k := by
  apply Multiplicative.ext
  simp only [toAdd_ofAdd,toAdd_zpow,zsmul_eq_mul,mul_one]
theorem bl1856 {ι:Type*} (n:ℕ)
    (φ:FreeGroup ι →* Monoid.CoprodI (fun _:ι => Multiplicative (ZMod n)))
    (hφ:∀ i:ι,φ (FreeGroup.of i) = Monoid.CoprodI.of (i := i) (Multiplicative.ofAdd 1)) :
    Function.Surjective φ := by
  intro z
  induction z using Monoid.CoprodI.induction_on with
  | one => exact ⟨1,φ.map_one⟩
  | of i z =>
    obtain ⟨k,hk⟩ := ZMod.intCast_surjective z.toAdd
    refine ⟨FreeGroup.of i ^ k,?_⟩
    rw [map_zpow,hφ,← map_zpow,← bl1068,hk]
    rfl
  | mul x y hx hy =>
    obtain ⟨a,ha⟩ := hx
    obtain ⟨b,hb⟩ := hy
    exact ⟨a * b,by rw [map_mul,ha,hb]⟩
theorem ofAdd_one_pow (n:ℕ) :
    (Multiplicative.ofAdd (1:ZMod n)) ^ n = 1 := by
  apply Multiplicative.ext
  simp only [toAdd_pow,toAdd_ofAdd,toAdd_one,nsmul_eq_mul,mul_one,ZMod.natCast_self]
theorem bl890 {ι:Type*} (n:ℕ)
    (φ:FreeGroup ι →* Monoid.CoprodI (fun _:ι => Multiplicative (ZMod n)))
    (hφ:∀ i:ι,φ (FreeGroup.of i) = Monoid.CoprodI.of (i := i) (Multiplicative.ofAdd 1)) :
    φ.ker = Subgroup.normalClosure (Set.range (fun i:ι => (FreeGroup.of i) ^ n)) := by
  let N := Subgroup.normalClosure (Set.range (fun i:ι => (FreeGroup.of i) ^ n))
  have hN:N ≤ φ.ker := by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨i,rfl⟩
    change φ (FreeGroup.of i ^ n) = 1
    rw [map_pow,hφ,← map_pow,ofAdd_one_pow,map_one]
  have hp:∀ i:ι,(QuotientGroup.mk' N (FreeGroup.of i)) ^ n = 1 := by
    intro i
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure ⟨i,rfl⟩)
  choose f hf using fun i:ι => bl270 n (QuotientGroup.mk' N (FreeGroup.of i)) (hp i)
  let ψ:Monoid.CoprodI (fun _:ι => Multiplicative (ZMod n)) →* (FreeGroup ι ⧸ N) :=
    Monoid.CoprodI.lift f
  have zJ7:ψ.comp φ = QuotientGroup.mk' N := by
    apply FreeGroup.ext_hom
    intro i
    change ψ (φ (FreeGroup.of i)) = QuotientGroup.mk' N (FreeGroup.of i)
    rw [hφ]
    exact (Monoid.CoprodI.lift_of f _).trans (hf i)
  apply le_antisymm
  · intro x hx
    apply (QuotientGroup.eq_one_iff x).mp
    change QuotientGroup.mk' N x = 1
    rw [← zJ7,MonoidHom.comp_apply]
    change ψ (φ x) = 1
    rw [MonoidHom.mem_ker.mp hx,map_one]
  · exact hN
theorem bl196 {ι:Type*} [DecidableEq ι]
    (a:FreeGroup ι) (ha:a.toWord.length = 1) :
    ∃ i:ι,a = FreeGroup.of i ∨ a = (FreeGroup.of i)⁻¹ := by
  obtain ⟨⟨i,b⟩,hw⟩ := List.length_eq_one_iff.mp ha
  have ZH:a = FreeGroup.mk [(i,b)] := FreeGroup.mk_toWord.symm.trans (congrArg FreeGroup.mk hw)
  refine ⟨i,?_⟩
  cases b
  · exact Or.inr ZH
  · exact Or.inl ZH
theorem bl1265 (m n:ℕ) :
    Subgroup.normalClosure (⋃ i ≤ 1,ART.rankRels (m := m) n i) =
      Subgroup.normalClosure (Set.range (fun i:Fin m => (FreeGroup.of i) ^ n)) := by
  apply le_antisymm
  · apply Subgroup.normalClosure_le_normal
    intro x hx
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
    obtain ⟨hi,hxi⟩ := Set.mem_iUnion.mp hi
    have hir:i = 0 ∨ i = 1 := by omega
    rcases hir with rfl | rfl
    · rw [ART.relators_zero,Set.mem_singleton_iff] at hxi
      rw [hxi]
      exact Subgroup.one_mem _
    · obtain ⟨a,hlen,rfl⟩ := (ART.bl945 n x).mp hxi
      obtain ⟨j,hj | hj⟩ := bl196 a hlen
      · rw [hj]
        exact Subgroup.subset_normalClosure ⟨j,rfl⟩
      · rw [hj,inv_pow]
        exact Subgroup.inv_mem _ (Subgroup.subset_normalClosure ⟨j,rfl⟩)
  · apply Subgroup.normalClosure_le_normal
    rintro _ ⟨i,rfl⟩
    apply Subgroup.subset_normalClosure
    refine Set.mem_iUnion.mpr ⟨1,Set.mem_iUnion.mpr ⟨le_refl 1,?_⟩⟩
    apply (ART.bl945 n _).mpr
    refine ⟨FreeGroup.of i,?_,rfl⟩
    rw [FreeGroup.toWord_of]
    rfl
theorem bl891 (m n:ℕ)
    (φ:FreeGroup (Fin m) →* Monoid.CoprodI (fun _:Fin m => Multiplicative (ZMod n)))
    (hφ:∀ i:Fin m,φ (FreeGroup.of i) =
      Monoid.CoprodI.of (i := i) (Multiplicative.ofAdd 1)) :
    φ.ker = Subgroup.normalClosure (⋃ i ≤ 1,ART.rankRels (m := m) n i) := by
  rw [bl1265]
  exact bl890 n φ hφ
theorem bl448 (m n:ℕ) :
    ∃ e:(FreeGroup (Fin m) ⧸ Subgroup.normalClosure
      (⋃ i ≤ 1,ART.rankRels (m := m) n i)) ≃*
      Monoid.CoprodI (fun _:Fin m => Multiplicative (ZMod n)),
      ∀ x:FreeGroup (Fin m),e (QuotientGroup.mk' _ x) =
        FreeGroup.lift (fun i => Monoid.CoprodI.of (i := i) (Multiplicative.ofAdd 1)) x := by
  let φ:FreeGroup (Fin m) →* Monoid.CoprodI (fun _:Fin m => Multiplicative (ZMod n)) :=
    FreeGroup.lift (fun i => Monoid.CoprodI.of (i := i) (Multiplicative.ofAdd 1))
  have hφ:∀ i:Fin m,φ (FreeGroup.of i) =
      Monoid.CoprodI.of (i := i) (Multiplicative.ofAdd 1) := fun _ => FreeGroup.lift_apply_of
  refine ⟨QuotientGroup.liftEquiv _ (bl1856 n φ hφ)
    (bl891 m n φ hφ).symm,?_⟩
  intro x
  rfl
end ART.RankOneQuotient
namespace ART.RankOneNormalForms
theorem bl919 {ι:Type*} (n:ℕ)
    (φ:FreeGroup ι →* Monoid.CoprodI (fun _:ι => Multiplicative (ZMod n)))
    (hφ:∀ i:ι,φ (FreeGroup.of i) =
      Monoid.CoprodI.of (i := i) (Multiplicative.ofAdd 1))
    (w:Monoid.CoprodI.Word (fun _:ι => Multiplicative (ZMod n))) :
    φ ((w.toList.map (fun l => FreeGroup.of l.1 ^ l.2.toAdd.valMinAbs)).prod) = w.prod := by
  rw [map_list_prod,List.map_map,Monoid.CoprodI.Word.prod]
  congr 1
  apply List.map_congr_left
  intro l _
  change φ (FreeGroup.of l.1 ^ l.2.toAdd.valMinAbs) =
    Monoid.CoprodI.of (M := fun _:ι => Multiplicative (ZMod n)) (i := l.1) l.2
  rw [map_zpow,hφ,← map_zpow]
  congr 1
  apply Multiplicative.ext
  simp only [toAdd_zpow,toAdd_ofAdd,zsmul_eq_mul,mul_one,ZMod.coe_valMinAbs]
theorem bl64 {ι:Type*} (n:ℕ)
    (w:Monoid.CoprodI.Word (fun _:ι => Multiplicative (ZMod n)))
    (l:Σ _:ι,Multiplicative (ZMod n)) (hl:l ∈ w.toList) :
    l.2.toAdd.valMinAbs ≠ 0 := by
  intro hz
  apply w.ne_one l hl
  apply Multiplicative.ext
  exact (ZMod.valMinAbs_eq_zero l.2.toAdd).mp hz
theorem bl774 {ι:Type*} [DecidableEq ι] (i:ι) (k:ℤ) :
    (FreeGroup.of i ^ k).toWord = List.replicate k.natAbs (i,decide (0 ≤ k)) := by
  cases k with
  | ofNat k =>
    simpa using FreeGroup.toWord_of_pow i k
  | negSucc k =>
    rw [zpow_negSucc,FreeGroup.toWord_inv,FreeGroup.toWord_of_pow]
    simp [FreeGroup.invRev,Int.natAbs_negSucc]
theorem bl771 {ι:Type*} [DecidableEq ι] (i:ι) (k:ℤ)
    (x:ι × Bool) (hx:x ∈ (FreeGroup.of i ^ k).toWord):x.1 = i := by
  rw [bl774] at hx
  exact congrArg Prod.fst (List.eq_of_mem_replicate hx)
theorem bl775 {ι:Type*} [DecidableEq ι]
    (i:ι) (k:ℤ) (hk:k ≠ 0):(FreeGroup.of i ^ k).toWord ≠ [] := by
  intro hnil
  have hlen := congrArg List.length hnil
  rw [bl774,List.length_replicate,List.length_nil] at hlen
  exact hk (Int.natAbs_eq_zero.mp hlen)
theorem bl876 {ι:Type*} [DecidableEq ι] (n:ℕ)
    (w:Monoid.CoprodI.Word (fun _:ι => Multiplicative (ZMod n))) :
    FreeGroup.IsReduced ((w.toList.map
      (fun l => (FreeGroup.of l.1 ^ l.2.toAdd.valMinAbs).toWord)).flatten) := by
  have zbv:[] ∉ w.toList.map
      (fun l => (FreeGroup.of l.1 ^ l.2.toAdd.valMinAbs).toWord) := by
    intro zcB
    obtain ⟨l,hl,hnil⟩ := List.mem_map.mp zcB
    exact bl775 l.1 l.2.toAdd.valMinAbs
      (bl64 n w l hl) hnil
  change List.IsChain _ _
  apply (List.isChain_flatten zbv).mpr
  constructor
  · intro L hL
    obtain ⟨l,_,rfl⟩ := List.mem_map.mp hL
    exact FreeGroup.isReduced_toWord
  · rw [List.isChain_map]
    apply w.chain_ne.imp
    intro l l' hne x hx y hy Jh
    have hxi := bl771 l.1 l.2.toAdd.valMinAbs x
      (List.mem_of_mem_getLast? hx)
    have hyi := bl771 l'.1 l'.2.toAdd.valMinAbs y
      (List.mem_of_mem_head? hy)
    exact False.elim (hne (hxi.symm.trans (Jh.trans hyi)))
theorem bl954 {ι:Type*} [DecidableEq ι] (L:List (FreeGroup ι)) :
    FreeGroup.mk (L.map FreeGroup.toWord).flatten = L.prod := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    rw [List.map_cons,List.flatten_cons,← FreeGroup.mul_mk,FreeGroup.mk_toWord,
      ih,List.prod_cons]
theorem bl1869 {ι:Type*} [DecidableEq ι] (n:ℕ)
    (w:Monoid.CoprodI.Word (fun _:ι => Multiplicative (ZMod n))) :
    ((w.toList.map (fun l => FreeGroup.of l.1 ^ l.2.toAdd.valMinAbs)).prod).toWord =
      (w.toList.map (fun l => (FreeGroup.of l.1 ^ l.2.toAdd.valMinAbs).toWord)).flatten := by
  rw [← bl954,List.map_map,FreeGroup.toWord_mk]
  exact FreeGroup.isReduced_iff_reduce_eq.mp (bl876 n w)
theorem bl1870 {ι:Type*} [DecidableEq ι] (i:ι) (k:ℤ) :
    (FreeGroup.of i ^ k).toWord =
      if 0 ≤ k then List.replicate k.natAbs (i,true)
      else List.replicate k.natAbs (i,false) := by
  rw [bl774]
  split <;> simp_all
theorem bl70 {ι:Type*} [DecidableEq ι] (n:ℕ) [NeZero n]
    (l:Σ _:ι,Multiplicative (ZMod n)) :
    (FreeGroup.of l.1 ^ l.2.toAdd.valMinAbs).toWord.length ≤ n / 2 := by
  rw [bl774,List.length_replicate]
  exact ZMod.natAbs_valMinAbs_le l.2.toAdd
theorem bl770 {ι:Type*} [DecidableEq ι] (n:ℕ)
    (w:Monoid.CoprodI.Word (fun _:ι => Multiplicative (ZMod n)))
    (x:ι × Bool)
    (hx:[x] <+: (w.toList.map
      (fun l => (FreeGroup.of l.1 ^ l.2.toAdd.valMinAbs).toWord)).flatten) :
    w.fstIdx = some x.1 := by
  induction w using Monoid.CoprodI.Word.consRecOn with
  | empty =>
    have hlen := hx.length_le
    simp only [Monoid.CoprodI.Word.empty_toList,List.map_nil,List.flatten_nil,
      List.length_singleton,List.length_nil] at hlen
    omega
  | cons i a w _ hne _ =>
    have ha0:a.toAdd.valMinAbs ≠ 0 := by
      intro hz
      apply hne
      apply Multiplicative.ext
      exact (ZMod.valMinAbs_eq_zero a.toAdd).mp hz
    have V6 := bl775 i a.toAdd.valMinAbs ha0
    change [x] <+: (FreeGroup.of i ^ a.toAdd.valMinAbs).toWord ++
      (w.toList.map (fun l => (FreeGroup.of l.1 ^ l.2.toAdd.valMinAbs).toWord)).flatten at hx
    have zdH := hx.head (by simp)
    simp only [List.head_cons,List.head_append_of_ne_nil V6] at zdH
    have hi := bl771 i a.toAdd.valMinAbs _ (List.head_mem V6)
    rw [← zdH] at hi
    rw [Monoid.CoprodI.Word.fstIdx_cons]
    exact congrArg some hi.symm
theorem bl1840 {ι:Type*} [DecidableEq ι]
    (n:ℕ) [NeZero n]
    (w:Monoid.CoprodI.Word (fun _:ι => Multiplicative (ZMod n)))
    (i:ι) (b:Bool) (k:ℕ)
    (hsub:List.replicate k (i,b) <:+: (w.toList.map
      (fun l => (FreeGroup.of l.1 ^ l.2.toAdd.valMinAbs).toWord)).flatten) :
    k ≤ n / 2 := by
  induction w using Monoid.CoprodI.Word.consRecOn with
  | empty =>
    have hlen := hsub.length_le
    simp only [Monoid.CoprodI.Word.empty_toList,List.map_nil,List.flatten_nil,
      List.length_replicate,List.length_nil] at hlen
    omega
  | cons j a w vN _ ih =>
    change List.replicate k (i,b) <:+: (FreeGroup.of j ^ a.toAdd.valMinAbs).toWord ++
      (w.toList.map (fun l => (FreeGroup.of l.1 ^ l.2.toAdd.valMinAbs).toWord)).flatten at hsub
    rcases List.infix_append_iff_ne_nil.mp hsub with ZQ | ZK | jw
    · have hlen := ZQ.length_le
      rw [List.length_replicate] at hlen
      exact hlen.trans (bl70 n ⟨j,a⟩)
    · exact ih ZK
    · obtain ⟨L,R,hL,hR,heq,zJY,zJZ⟩ := jw
      obtain ⟨_,ZiG,ZiH⟩ := List.replicate_eq_append_iff.mp heq
      have ZCL:L.head hL = (i,b) := (List.eq_replicate_iff.mp ZiG).2 _ (List.head_mem hL)
      have ZiI:R.head hR = (i,b) := (List.eq_replicate_iff.mp ZiH).2 _ (List.head_mem hR)
      have zaB := zJY.subset (List.head_mem hL)
      rw [ZCL] at zaB
      have hij := bl771 j a.toAdd.valMinAbs (i,b) zaB
      have zWK:[R.head hR] <+: R :=
        List.singleton_prefix_iff_head?_eq_some.mpr (List.head?_eq_some_head hR)
      rw [ZiI] at zWK
      have zWY := bl770 n w (i,b) (zWK.trans zJZ)
      rw [hij] at zWY
      exact False.elim (vN zWY)
theorem bl1841 {ι:Type*} [DecidableEq ι]
    (n:ℕ) [NeZero n]
    (w:Monoid.CoprodI.Word (fun _:ι => Multiplicative (ZMod n)))
    (i:ι) (b:Bool) (k:ℕ)
    (hsub:List.replicate k (i,b) <:+:
      ((w.toList.map (fun l => FreeGroup.of l.1 ^ l.2.toAdd.valMinAbs)).prod).toWord) :
    k ≤ n / 2 := by
  rw [bl1869] at hsub
  exact bl1840 n w i b k hsub
end ART.RankOneNormalForms
namespace ART.BalancedExponents
theorem bl1886 (n:ℕ) (hn:Odd n) (x:ℤ)
    (hlo:-((n / 2:ℕ):ℤ) ≤ x) (hhi:x ≤ ((n / 2:ℕ):ℤ)) :
    (x:ZMod n).valMinAbs = x := by
  have zpB:(n:ℤ) = 2 * ((n / 2:ℕ):ℤ) + 1 := by
    have h := Nat.two_mul_div_two_add_one_of_odd hn
    omega
  have Ziz:n ≠ 0 := by
    intro hz
    rw [hz] at zpB
    omega
  let:NeZero n := ⟨Ziz⟩
  apply (ZMod.valMinAbs_spec (x:ZMod n) x).mpr
  refine ⟨rfl,?_⟩
  change -(n:ℤ) < x * 2 ∧ x * 2 ≤ (n:ℤ)
  omega
end ART.BalancedExponents
namespace ART.RankOneBalancedWords
theorem bl301 {ι:Type*} [DecidableEq ι]
    (i:ι) (b:Bool) (L:List (ι × Bool)) (hred:FreeGroup.IsReduced ((i,b) :: L)) :
    ∃ k:ℕ,∃ R:List (ι × Bool),0 < k ∧
      (i,b) :: L = List.replicate k (i,b) ++ R ∧
      ∀ y ∈ R.head?,y.1 ≠ i := by
  induction L generalizing i b with
  | nil =>
    exact ⟨1,[],by omega,rfl,by simp⟩
  | cons y L ih =>
    by_cases hy:y.1 = i
    · have hb:b = y.2 := (FreeGroup.isReduced_cons_cons.mp hred).1 hy.symm
      have heq:y = (i,b) := Prod.ext hy hb.symm
      subst y
      obtain ⟨k,R,hk,ZH,vN⟩ :=
        ih i b (FreeGroup.isReduced_cons_cons.mp hred).2
      refine ⟨k + 1,R,by omega,?_,vN⟩
      rw [List.replicate_succ,List.cons_append,← ZH]
    · refine ⟨1,y :: L,by omega,rfl,?_⟩
      intro z hz
      simp only [List.head?_cons,Option.mem_some_iff] at hz
      subst z
      exact hy
theorem bl794 {ι:Type*} [DecidableEq ι] (n:ℕ)
    (w:Monoid.CoprodI.Word (fun _:ι => Multiplicative (ZMod n))) :
    ((w.toList.map (fun l =>
      (FreeGroup.of l.1 ^ l.2.toAdd.valMinAbs).toWord)).flatten).head?.map Prod.fst = w.fstIdx := by
  induction w using Monoid.CoprodI.Word.consRecOn with
  | empty => rfl
  | cons i a w _ hne _ =>
    have ha0:a.toAdd.valMinAbs ≠ 0 := by
      intro hz
      apply hne
      apply Multiplicative.ext
      exact (ZMod.valMinAbs_eq_zero a.toAdd).mp hz
    have V6 := ART.RankOneNormalForms.bl775 i a.toAdd.valMinAbs ha0
    change ((FreeGroup.of i ^ a.toAdd.valMinAbs).toWord ++
      (w.toList.map (fun l => (FreeGroup.of l.1 ^ l.2.toAdd.valMinAbs).toWord)).flatten).head?.map Prod.fst = _
    rw [List.head?_append_of_ne_nil _ V6,List.head?_eq_some_head V6,
      Option.map_some,Monoid.CoprodI.Word.fstIdx_cons]
    congr 1
    exact ART.RankOneNormalForms.bl771 i a.toAdd.valMinAbs _
      (List.head_mem V6)
theorem bl221 {ι:Type*} [DecidableEq ι] (n:ℕ) (hn:Odd n)
    (L:List (ι × Bool)) (hred:FreeGroup.IsReduced L)
    (zF:∀ i b k,List.replicate k (i,b) <:+: L → k ≤ n / 2) :
    ∃ w:Monoid.CoprodI.Word (fun _:ι => Multiplicative (ZMod n)),
      (w.toList.map (fun l =>
        (FreeGroup.of l.1 ^ l.2.toAdd.valMinAbs).toWord)).flatten = L := by
  induction L using (measure List.length).wf.induction with
  | h L ih =>
    cases L with
    | nil => exact ⟨Monoid.CoprodI.Word.empty,rfl⟩
    | cons x L =>
      rcases x with ⟨i,b⟩
      obtain ⟨k,R,hk,ZH,vN⟩ := bl301 i b L hred
      have zA3:List.replicate k (i,b) <+: (i,b) :: L := ⟨R,ZH.symm⟩
      have ZH4 := zF i b k zA3.isInfix
      have ZiJ:R <:+: (i,b) :: L := by
        rw [ZH]
        exact (List.suffix_append _ _).isInfix
      have z1G := hred.artFactor ZiJ
      have Zek:∀ j c t,List.replicate t (j,c) <:+: R → t ≤ n / 2 := by
        intro j c t ht
        exact zF j c t (ht.trans ZiJ)
      have Qu := congrArg List.length ZH
      simp only [List.length_cons,List.length_append,List.length_replicate] at Qu
      have q5:R.length < ((i,b) :: L).length := by
        simp only [List.length_cons]
        omega
      obtain ⟨w,hw⟩ := ih R q5 z1G Zek
      let q:ℤ := if b then (k:ℤ) else -(k:ℤ)
      have hqlo:-((n / 2:ℕ):ℤ) ≤ q := by
        dsimp [q]
        split <;> omega
      have hqhi:q ≤ ((n / 2:ℕ):ℤ) := by
        dsimp [q]
        split <;> omega
      have z1u := ART.BalancedExponents.bl1886 n hn q hqlo hqhi
      have hq0:q ≠ 0 := by
        dsimp [q]
        split <;> omega
      let a:Multiplicative (ZMod n) := Multiplicative.ofAdd (q:ZMod n)
      have hane:a ≠ 1 := by
        intro Zix
        have ZqK := congrArg Multiplicative.toAdd Zix
        change (q:ZMod n) = 0 at ZqK
        have ZCM := (ZMod.valMinAbs_eq_zero (q:ZMod n)).mpr ZqK
        rw [z1u] at ZCM
        exact hq0 ZCM
      have zWY:w.fstIdx ≠ some i := by
        intro heq
        have zdH:R.head?.map Prod.fst = some i := by
          rw [← hw]
          exact (bl794 n w).trans heq
        obtain ⟨y,hy,hyi⟩ := Option.map_eq_some_iff.mp zdH
        exact vN y hy hyi
      have V6:(FreeGroup.of i ^ a.toAdd.valMinAbs).toWord = List.replicate k (i,b) := by
        change (FreeGroup.of i ^ (q:ZMod n).valMinAbs).toWord = _
        rw [z1u,ART.RankOneNormalForms.bl1870]
        cases b <;> simp [q]
      refine ⟨Monoid.CoprodI.Word.cons a w zWY hane,?_⟩
      change (FreeGroup.of i ^ a.toAdd.valMinAbs).toWord ++
        (w.toList.map (fun l => (FreeGroup.of l.1 ^ l.2.toAdd.valMinAbs).toWord)).flatten = _
      rw [V6,hw]
      exact ZH.symm
theorem bl69 {ι:Type*} [DecidableEq ι] (n:ℕ) (hn:Odd n)
    (φ:FreeGroup ι →* Monoid.CoprodI (fun _:ι => Multiplicative (ZMod n)))
    (hφ:∀ i:ι,φ (FreeGroup.of i) =
      Monoid.CoprodI.of (i := i) (Multiplicative.ofAdd 1))
    (x:FreeGroup ι)
    (zF:∀ i b k,List.replicate k (i,b) <:+: x.toWord → k ≤ n / 2) :
    (((Monoid.CoprodI.Word.equiv (φ x)).toList.map
      (fun l => FreeGroup.of l.1 ^ l.2.toAdd.valMinAbs)).prod) = x := by
  obtain ⟨w,hw⟩ := bl221 n hn x.toWord FreeGroup.isReduced_toWord zF
  have ZiK:(w.toList.map (fun l => FreeGroup.of l.1 ^ l.2.toAdd.valMinAbs)).prod = x := by
    apply FreeGroup.toWord_injective
    rw [ART.RankOneNormalForms.bl1869,hw]
  have zg1:w.prod = φ x := by
    rw [← ART.RankOneNormalForms.bl919 n φ hφ w,ZiK]
  have heq:Monoid.CoprodI.Word.equiv (φ x) = w := by
    rw [← zg1]
    exact Monoid.CoprodI.Word.equiv.apply_symm_apply w
  rw [heq]
  exact ZiK
end ART.RankOneBalancedWords
namespace ART.RankOneRepresentatives
theorem bl68 (m n:ℕ)
    (w v:Monoid.CoprodI.Word (fun _:Fin m => Multiplicative (ZMod n))) :
    (w.toList.map (fun l => FreeGroup.of l.1 ^ l.2.toAdd.valMinAbs)).prod =
      (v.toList.map (fun l => FreeGroup.of l.1 ^ l.2.toAdd.valMinAbs)).prod ↔
        w.prod = v.prod := by
  let φ:FreeGroup (Fin m) →* Monoid.CoprodI (fun _:Fin m => Multiplicative (ZMod n)) :=
    FreeGroup.lift (fun i => Monoid.CoprodI.of (i := i) (Multiplicative.ofAdd 1))
  have hφ:∀ i:Fin m,φ (FreeGroup.of i) =
      Monoid.CoprodI.of (i := i) (Multiplicative.ofAdd 1) :=
    fun _ => FreeGroup.lift_apply_of
  constructor
  · intro h
    rw [← RankOneNormalForms.bl919 n φ hφ w,
      ← RankOneNormalForms.bl919 n φ hφ v,h]
  · intro h
    have hwv:w = v := Monoid.CoprodI.Word.equiv.symm.injective h
    rw [hwv]
theorem bl65 (m n:ℕ)
    (x y:FreeGroup (Fin m)) :
    let w := Monoid.CoprodI.Word.equiv
      (FreeGroup.lift (fun i:Fin m =>
        Monoid.CoprodI.of (i := i) (Multiplicative.ofAdd (1:ZMod n))) x)
    let v := Monoid.CoprodI.Word.equiv
      (FreeGroup.lift (fun i:Fin m =>
        Monoid.CoprodI.of (i := i) (Multiplicative.ofAdd (1:ZMod n))) y)
    (w.toList.map (fun l => FreeGroup.of l.1 ^ l.2.toAdd.valMinAbs)).prod =
      (v.toList.map (fun l => FreeGroup.of l.1 ^ l.2.toAdd.valMinAbs)).prod ↔
        QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ 1,ART.rankRels n i)) x =
          QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ 1,ART.rankRels n i)) y := by
  dsimp only
  rw [bl68]
  have zg1 (q:Monoid.CoprodI (fun _:Fin m => Multiplicative (ZMod n))) :
      (Monoid.CoprodI.Word.equiv q).prod = q :=
    Monoid.CoprodI.Word.equiv.symm_apply_apply q
  rw [zg1,zg1]
  obtain ⟨e,he⟩ := RankOneQuotient.bl448 m n
  rw [← he x,← he y]
  exact e.injective.eq_iff
theorem bl67 (m n:ℕ) (x:FreeGroup (Fin m)) :
    let w := Monoid.CoprodI.Word.equiv
      (FreeGroup.lift (fun i:Fin m =>
        Monoid.CoprodI.of (i := i) (Multiplicative.ofAdd (1:ZMod n))) x)
    QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ 1,ART.rankRels n i))
      ((w.toList.map (fun l => FreeGroup.of l.1 ^ l.2.toAdd.valMinAbs)).prod) =
        QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ 1,ART.rankRels n i)) x := by
  dsimp only
  obtain ⟨e,he⟩ := RankOneQuotient.bl448 m n
  apply e.injective
  rw [he,he]
  rw [RankOneNormalForms.bl919 n _ (fun _ => FreeGroup.lift_apply_of)]
  exact Monoid.CoprodI.Word.equiv.symm_apply_apply _
theorem bl1204 (m n:ℕ) (hn:Odd n) :
    Set.range (fun x:FreeGroup (Fin m) =>
      ((Monoid.CoprodI.Word.equiv
        (FreeGroup.lift (fun i:Fin m => Monoid.CoprodI.of (i := i)
          (Multiplicative.ofAdd (1:ZMod n))) x)).toList.map
            (fun l => FreeGroup.of l.1 ^ l.2.toAdd.valMinAbs)).prod) =
      {x | ∀ i b k,List.replicate k (i,b) <:+: x.toWord → k ≤ n / 2} := by
  let:NeZero n := ⟨by obtain ⟨k,hk⟩ := hn; omega⟩
  ext x
  constructor
  · rintro ⟨y,rfl⟩ i b k hsub
    exact RankOneNormalForms.bl1841 n _ i b k hsub
  · intro hx
    refine ⟨x,?_⟩
    exact RankOneBalancedWords.bl69 n hn _
      (fun _ => FreeGroup.lift_apply_of) x hx
theorem bl212 (m n:ℕ) (hn:Odd n)
    (x:FreeGroup (Fin m)) :
    ∃! y:FreeGroup (Fin m),
      (∀ i b k,List.replicate k (i,b) <:+: y.toWord → k ≤ n / 2) ∧
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ 1,ART.rankRels n i)) y =
        QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ 1,ART.rankRels n i)) x := by
  let w := Monoid.CoprodI.Word.equiv
    (FreeGroup.lift (fun i:Fin m => Monoid.CoprodI.of (i := i)
      (Multiplicative.ofAdd (1:ZMod n))) x)
  let:NeZero n := ⟨by obtain ⟨k,hk⟩ := hn; omega⟩
  refine ⟨(w.toList.map (fun l => FreeGroup.of l.1 ^ l.2.toAdd.valMinAbs)).prod,
    ⟨?_,bl67 m n x⟩,?_⟩
  · exact RankOneNormalForms.bl1841 n w
  · intro z hz
    have heq := (bl65 m n z x).mpr hz.2
    have Zw3 := RankOneBalancedWords.bl69 n hn
      (FreeGroup.lift (fun i:Fin m => Monoid.CoprodI.of (i := i)
        (Multiplicative.ofAdd (1:ZMod n))))
      (fun _ => FreeGroup.lift_apply_of) z hz.1
    rw [Zw3] at heq
    exact heq
end ART.RankOneRepresentatives
namespace ART
theorem bl107 {m:ℕ} (n:ℕ) (hn:Odd n)
    (x:FreeGroup (Fin m)) :
    x ∈ canonicalWords n 1 ↔
      ∀ i b k,List.replicate k (i,b) <:+: x.toWord → k ≤ n / 2 := by
  have _ := hn
  rfl
theorem bl1227 {m:ℕ} (n:ℕ) (hn:Odd n)
    (hex:∀ x:FreeGroup (Fin m),∃! y:FreeGroup (Fin m),
      (∀ i b k,List.replicate k (i,b) <:+: y.toWord → k ≤ n / 2) ∧
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ 1,rankRels n i)) y =
        QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ 1,rankRels n i)) x)
    (x:FreeGroup (Fin m)) :
    (∀ i b k,List.replicate k (i,b) <:+: (Ar108 n 1 x).toWord → k ≤ n / 2) ∧
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ 1,rankRels n i))
        (Ar108 n 1 x) =
          QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ 1,rankRels n i)) x := by
  have _ := hn
  rw [Ar108,StageRaw.bl999]
  exact Classical.epsilon_spec ((hex x).exists)
theorem bl1226 {m:ℕ} (n:ℕ) (hn:Odd n)
    (x:FreeGroup (Fin m)) :
    Ar108 n 1 x =
      ((Monoid.CoprodI.Word.equiv
        (FreeGroup.lift (fun i:Fin m => Monoid.CoprodI.of (i := i)
          (Multiplicative.ofAdd (1:ZMod n))) x)).toList.map
            (fun l => FreeGroup.of l.1 ^ l.2.toAdd.valMinAbs)).prod := by
  obtain ⟨y,hy,zvu⟩ := RankOneRepresentatives.bl212 m n hn x
  have zoU := bl1227 n hn
    (RankOneRepresentatives.bl212 m n hn) x
  have ZiL :
      (∀ i b k,List.replicate k (i,b) <:+:
        (((Monoid.CoprodI.Word.equiv
          (FreeGroup.lift (fun i:Fin m => Monoid.CoprodI.of (i := i)
            (Multiplicative.ofAdd (1:ZMod n))) x)).toList.map
              (fun l => FreeGroup.of l.1 ^ l.2.toAdd.valMinAbs)).prod).toWord → k ≤ n / 2) ∧
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ 1,rankRels n i))
        (((Monoid.CoprodI.Word.equiv
          (FreeGroup.lift (fun i:Fin m => Monoid.CoprodI.of (i := i)
            (Multiplicative.ofAdd (1:ZMod n))) x)).toList.map
              (fun l => FreeGroup.of l.1 ^ l.2.toAdd.valMinAbs)).prod) =
        QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ 1,rankRels n i)) x := by
    let:NeZero n := ⟨by obtain ⟨k,hk⟩ := hn; omega⟩
    exact ⟨RankOneNormalForms.bl1841 n _,
      RankOneRepresentatives.bl67 m n x⟩
  exact (zvu _ zoU).trans (zvu _ ZiL).symm
theorem rankOne_image (m n:ℕ) (hn:Odd n) :
    canonicalWords (m := m) n 1 = Set.range (Ar108 n 1) := by
  have hfun := funext (bl1226 (m := m) n hn)
  rw [hfun,RankOneRepresentatives.bl1204 m n hn]
  ext x
  exact bl107 n hn x
theorem rankOne_fixed {m:ℕ} (n:ℕ) (hn:Odd n)
    (x:FreeGroup (Fin m)) (hx:x ∈ canonicalWords n 1) :
    Ar108 n 1 x = x := by
  rw [bl1226 n hn]
  exact RankOneBalancedWords.bl69 n hn _
    (fun _ => FreeGroup.lift_apply_of) x ((bl107 n hn x).mp hx)
theorem bl1259 {m:ℕ} (n:ℕ) (hn:Odd n)
    (x y:FreeGroup (Fin m)) :
    Ar108 n 1 x = Ar108 n 1 y ↔
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ 1,rankRels n i)) x =
        QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ 1,rankRels n i)) y := by
  rw [bl1226 n hn,bl1226 n hn]
  exact RankOneRepresentatives.bl65 m n x y
theorem bl1074 (m n:ℕ) (hn:Odd n) :
    (1:FreeGroup (Fin m)) ∈ canonicalWords n 1 := by
  apply (bl107 n hn 1).mpr
  intro i b k hsub
  have hlen := hsub.length_le
  simp only [FreeGroup.toWord_one,List.length_replicate,List.length_nil] at hlen
  omega
theorem bl1274 {m:ℕ} (n:ℕ) (hn:Odd n)
    (A:FreeGroup (Fin m)) (hA:A ∈ canonicalWords n 1)
    (b:FreeGroup (Fin m)) (hb:b ≠ 1) (hsub:b.toWord <:+: A.toWord) :
    b ∉ Subgroup.normalClosure (⋃ i ≤ 1,rankRels n i) := by
  have ZiC:b ∈ canonicalWords n 1 := by
    apply (bl107 n hn b).mpr
    intro i c k hrun
    exact (bl107 n hn A).mp hA i c k (hrun.trans hsub)
  intro hmem
  have hq:QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ 1,rankRels n i)) b =
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ 1,rankRels n i)) 1 := by
    rw [map_one]
    exact (QuotientGroup.eq_one_iff b).mpr hmem
  have heq := (bl1259 n hn b 1).mpr hq
  rw [rankOne_fixed n hn b ZiC,
    rankOne_fixed n hn 1 (bl1074 m n hn)] at heq
  exact hb heq
theorem bl1263 {m:ℕ} (n:ℕ) (hn:Odd n)
    (x:FreeGroup (Fin m))
    (ZV:¬Ar5 n 1 ((n:ℚ) / 2 - 5 * 15 - 2) x) :
    x ∈ canonicalWords n 1 := by
  apply (bl107 n hn x).mpr
  intro i b k hrun
  by_contra hk
  let a:FreeGroup (Fin m) := FreeGroup.mk [(i,b)]
  have zJ0:a.toWord = [(i,b)] := by
    rw [FreeGroup.toWord_mk]
    exact FreeGroup.IsCyclicallyReduced.singleton.isReduced.reduce_eq
  have zlO:a.toWord.length = 1 := by rw [zJ0]; rfl
  have zgp := bl866 a zlO
  have Vd:FreeGroup.IsCyclicallyReduced a.toWord := by
    rw [zJ0]
    exact FreeGroup.IsCyclicallyReduced.singleton
  have zpB:(n:ℚ) / 2 < (k:ℚ) := by
    apply (div_lt_iff₀ (by norm_num:(0:ℚ) < 2)).mpr
    have hnat:n < k * 2 := by omega
    exact_mod_cast hnat
  have Qe:(n:ℚ) / 2 - 5 * 15 - 2 ≤ (n:ℚ) / 2 :=
    (sub_le_self _ (by norm_num:(0:ℚ) ≤ 2)).trans
      (sub_le_self _ (by norm_num:(0:ℚ) ≤ 5 * 15))
  apply ZV
  apply (bl786 n 1 _ x).mpr
  refine ⟨a,zgp,Vd,
    (bl945 n (a ^ n)).mpr ⟨a,zlO,rfl⟩,
    k,List.replicate k (i,b),?_,hrun,?_⟩
  · rw [zJ0,List.flatten_replicate_singleton]
  · rw [zlO,Nat.cast_one,mul_one,List.length_replicate]
    exact Qe.trans_lt zpB
end ART
namespace ART
theorem bl1878 {m:ℕ} (n:ℕ) (hn:Odd n)
    (A B p q X d₁ d₂ d₃:FreeGroup (Fin m))
    (htri:Ar7 n 1 d₁ d₂ d₃)
    (ZQ:A.toWord = p.toWord ++ d₁.toWord ++ X.toWord)
    (ZK:B.toWord = X⁻¹.toWord ++ d₂.toWord ++ q.toWord)
    (zBo:FreeGroup.IsReduced
      (p.toWord ++ d₁.toWord ++ d₂.toWord ++ q.toWord))
    (Vq:FreeGroup.IsReduced (p.toWord ++ d₃.toWord ++ q.toWord))
    (zF:∀ i b k,List.replicate k (i,b) <:+:
      p.toWord ++ d₃.toWord ++ q.toWord → k ≤ n / 2) :
    Ar85 n 1 A B p q X d₁ d₂ d₃ := by
  let C := FreeGroup.mk (p.toWord ++ d₃.toWord ++ q.toWord)
  have XF:C.toWord = p.toWord ++ d₃.toWord ++ q.toWord := by
    rw [FreeGroup.toWord_mk,Vq.reduce_eq]
  have zMb:C ∈ canonicalWords n 1 := by
    apply (bl107 n hn C).mpr
    rwa [XF]
  have hA:A = p * d₁ * X := by
    simpa only [← FreeGroup.mul_mk,FreeGroup.mk_toWord] using congrArg FreeGroup.mk ZQ
  have hB:B = X⁻¹ * d₂ * q := by
    simpa only [← FreeGroup.mul_mk,FreeGroup.mk_toWord] using congrArg FreeGroup.mk ZK
  have hC:C = p * d₃ * q := by
    simp only [C,← FreeGroup.mul_mk,FreeGroup.mk_toWord]
  have hAB:A * B = p * (d₁ * d₂) * q := by
    rw [hA,hB]
    simp only [mul_assoc,mul_inv_cancel_left]
  let f := QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ 1,rankRels (m := m) n i))
  have hd:f (d₁ * d₂) = f d₃ := by
    apply QuotientGroup.eq_iff_div_mem.mpr
    simpa only [div_eq_mul_inv] using ((bl832 n 1 _ _ _).mp htri).2.2.2
  have zdR:f (A * B) = f C := by
    calc
      f (A * B) = f p * f (d₁ * d₂) * f q := by rw [hAB,map_mul,map_mul]
      _ = f p * f d₃ * f q := congrArg (fun z => f p * z * f q) hd
      _ = f C := by rw [hC,map_mul,map_mul]
  have hcan := (bl1259 n hn (A * B) C).mpr zdR
  rw [rankOne_fixed n hn C zMb] at hcan
  apply (bl1877 n 1 A B p q X d₁ d₂ d₃).mpr
  exact ⟨htri,ZQ,ZK,zBo,by rw [hcan,XF]⟩
end ART
namespace ART.RankOneSeamDecomposition
theorem bl883 {ι:Type*} (L:List (ι × Bool))
    (hL:FreeGroup.IsReduced L):FreeGroup.IsReduced L.reverse := by
  apply List.isChain_reverse.mpr
  exact hL.imp (fun a b h hab => (h hab.symm).symm)
theorem bl308 {ι:Type*} [DecidableEq ι]
    (L:List (ι × Bool)) (hL:FreeGroup.IsReduced L) (hLn:L ≠ []) :
    ∃ c:ι × Bool,∃ k:ℕ,∃ R:List (ι × Bool),
      0 < k ∧ L = List.replicate k c ++ R ∧
      (∀ y ∈ R.head?,y.1 ≠ c.1) ∧ L.head? = some c := by
  cases L with
  | nil => exact False.elim (hLn rfl)
  | cons c T =>
    obtain ⟨k,R,hk,ZH,VZ⟩ :=
      RankOneBalancedWords.bl301 c.1 c.2 T hL
    exact ⟨c,k,R,hk,ZH,VZ,rfl⟩
theorem bl281 {ι:Type*} [DecidableEq ι]
    (L:List (ι × Bool)) (hL:FreeGroup.IsReduced L) (hLn:L ≠ []) :
    ∃ c:ι × Bool,∃ k:ℕ,∃ P:List (ι × Bool),
      0 < k ∧ L = P ++ List.replicate k c ∧
      (∀ y ∈ P.getLast?,y.1 ≠ c.1) ∧ L.getLast? = some c := by
  have hrev:L.reverse ≠ [] := by
    intro h
    exact hLn (List.reverse_eq_nil_iff.mp h)
  obtain ⟨c,k,R,hk,ZH,VZ,zdH⟩ :=
    bl308 L.reverse (bl883 L hL) hrev
  refine ⟨c,k,R.reverse,hk,?_,?_,?_⟩
  · have h := congrArg List.reverse ZH
    simpa only [List.reverse_reverse,List.reverse_append,List.reverse_replicate] using h
  · intro y hy
    rw [List.getLast?_reverse] at hy
    exact VZ y hy
  · simpa only [List.head?_reverse] using zdH
theorem bl654 {ι:Type*} [DecidableEq ι]
    (U V:List (ι × Bool)) (hred:FreeGroup.IsReduced (U ++ V))
    (hU:U ≠ []) (hV:V ≠ [])
    (hgen:∀ a ∈ U.getLast?,∀ b ∈ V.head?,a.1 = b.1) :
    ∃ P Q:List (ι × Bool),∃ c:ι × Bool,∃ u v:ℕ,
      0 < u ∧ 0 < v ∧ U = P ++ List.replicate u c ∧
      V = List.replicate v c ++ Q ∧
      (∀ x ∈ P.getLast?,x.1 ≠ c.1) ∧
      (∀ x ∈ Q.head?,c.1 ≠ x.1) := by
  obtain ⟨a,u,P,hu,hUP,zP,Yf⟩ :=
    bl281 U hred.left_of_append hU
  obtain ⟨b,v,Q,hv,hVQ,VZ,zdH⟩ :=
    bl308 V hred.right_of_append hV
  have hfst:a.1 = b.1 := hgen a Yf b zdH
  have hsnd:a.2 = b.2 := (List.isChain_append.mp hred).2.2 a Yf b zdH hfst
  have hab:a = b := Prod.ext hfst hsnd
  subst b
  exact ⟨P,Q,a,u,v,hu,hv,hUP,hVQ,zP,
    fun x hx => Ne.symm (VZ x hx)⟩
theorem bl229 {ι:Type*} [DecidableEq ι]
    (U V:List (ι × Bool)) (B:ℕ) (hred:FreeGroup.IsReduced (U ++ V))
    (hU:U ≠ []) (hV:V ≠ [])
    (hgen:∀ a ∈ U.getLast?,∀ b ∈ V.head?,a.1 = b.1)
    (hUb:∀ i b k,List.replicate k (i,b) <:+: U → k ≤ B)
    (hVb:∀ i b k,List.replicate k (i,b) <:+: V → k ≤ B) :
    ∃ P Q:List (ι × Bool),∃ c:ι × Bool,∃ u v:ℕ,
      0 < u ∧ 0 < v ∧ U = P ++ List.replicate u c ∧
      V = List.replicate v c ++ Q ∧
      (∀ x ∈ P.getLast?,x.1 ≠ c.1) ∧
      (∀ x ∈ Q.head?,c.1 ≠ x.1) ∧ u ≤ B ∧ v ≤ B := by
  obtain ⟨P,Q,c,u,v,hu,hv,hUP,hVQ,ZQ,ZK⟩ :=
    bl654 U V hred hU hV hgen
  refine ⟨P,Q,c,u,v,hu,hv,hUP,hVQ,ZQ,ZK,?_,?_⟩
  · apply hUb c.1 c.2 u
    rw [hUP]
    exact List.infix_append_right
  · apply hVb c.1 c.2 v
    rw [hVQ]
    exact List.infix_append_left
end ART.RankOneSeamDecomposition
namespace ART
theorem bl1192 {m:ℕ}
    (W:List (Fin m × Bool)) (c:Fin m × Bool)
    (hfew:W.countP (fun x => x != c) < 15)
    (z:FreeGroup (Fin m)) (hz:IsPrimitive z)
    (Vm:(List.replicate 15 z.toWord).flatten <:+: W):z.toWord.length = 1 := by
  have zfi := Vm.countP_le (p := fun x => x != c)
  simp only [List.countP_flatten,List.map_replicate,List.sum_replicate,
    nsmul_eq_mul,Nat.cast_id] at zfi
  have z4L:z.toWord.countP (fun x => x != c) = 0 := by omega
  have hall:∀ x ∈ z.toWord,x = c := by
    intro x hx
    have h := List.countP_eq_zero.mp z4L x hx
    simpa only [bne_iff_ne,not_not] using h
  have hrep:z.toWord = List.replicate z.toWord.length c :=
    List.eq_replicate_iff.mpr ⟨rfl,hall⟩
  have vF:(FreeGroup.mk [c]) ^ z.toWord.length = z := by
    rw [FreeGroup.pow_mk,List.flatten_replicate_singleton,← hrep,FreeGroup.mk_toWord]
  exact hz.exponent_eq_one vF
theorem bl855 {m:ℕ} (n r:ℕ) (hr:1 ≤ r)
    (E:FreeGroup (Fin m)) (c:Fin m × Bool)
    (hfew:E.toWord.countP (fun x => x != c) < 15):Ar12 n r 15 E := by
  apply (bl854 n r 15 E).mpr
  intro z hz hnot Vm
  have zBb := bl1192 E.toWord c hfew z hz Vm
  have ZH5:z ^ n ∈ rankRels n 1 := (bl945 n (z ^ n)).mpr ⟨z,zBb,rfl⟩
  exact hnot (Set.mem_iUnion.mpr ⟨1,Set.mem_iUnion.mpr ⟨hr,ZH5⟩⟩)
theorem bl856 {m:ℕ} (n r:ℕ) (hr:1 ≤ r)
    (E:FreeGroup (Fin m)) (c:Fin m × Bool) (K:ℕ)
    (ZH:E.toWord = List.replicate K c):Ar12 n r 15 E := by
  apply bl855 n r hr E c
  rw [ZH]
  simp only [List.countP_replicate,bne_self_eq_false,Bool.false_eq_true,ite_false]
  omega
theorem bl857 {m:ℕ} (n r:ℕ) (hr:1 ≤ r)
    (E:FreeGroup (Fin m)) (x c:Fin m × Bool) (K:ℕ)
    (ZH:E.toWord = [x] ++ List.replicate K c):Ar12 n r 15 E := by
  apply bl855 n r hr E c
  rw [ZH]
  simp only [List.countP_append,List.countP_cons,List.countP_nil,
    List.countP_replicate,bne_self_eq_false,Bool.false_eq_true,ite_false,add_zero]
  split <;> omega
theorem bl858 {m:ℕ} (n r:ℕ) (hr:1 ≤ r)
    (E:FreeGroup (Fin m)) (x c:Fin m × Bool) (K:ℕ)
    (ZH:E.toWord = List.replicate K c ++ [x]):Ar12 n r 15 E := by
  apply bl855 n r hr E c
  rw [ZH]
  simp only [List.countP_append,List.countP_cons,List.countP_nil,
    List.countP_replicate,bne_self_eq_false,Bool.false_eq_true,ite_false,zero_add]
  split <;> omega
theorem bl957 {m:ℕ} (n r:ℕ) (hr:1 ≤ r)
    (D:FreeGroup (Fin m)) (c:Fin m × Bool) (K:ℕ)
    (ZH:D.toWord = List.replicate K c) :
    Ar12 n r 15 D ∧
      (∀ E:FreeGroup (Fin m),∀ x:Fin m × Bool,
        E.toWord = [x] ++ D.toWord → Ar12 n r 15 E) ∧
      (∀ E:FreeGroup (Fin m),∀ x:Fin m × Bool,
        E.toWord = D.toWord ++ [x] → Ar12 n r 15 E) := by
  refine ⟨bl856 n r hr D c K ZH,?_,?_⟩
  · intro E x hE
    exact bl857 n r hr E x c K (by rw [hE,ZH])
  · intro E x hE
    exact bl858 n r hr E x c K (by rw [hE,ZH])
theorem bl349 {m:ℕ}
    (g D:FreeGroup (Fin m)) (hg:g.toWord.length = 1) (k:ℤ) (hD:D = g ^ k) :
    ∃ c:Fin m × Bool,∃ K:ℕ,D.toWord = List.replicate K c := by
  obtain ⟨c,hc⟩ := List.length_eq_one_iff.mp hg
  have ZkA:FreeGroup.IsCyclicallyReduced g.toWord := by
    rw [hc]
    exact FreeGroup.IsCyclicallyReduced.singleton
  cases k with
  | ofNat K =>
    refine ⟨c,K,?_⟩
    rw [Int.ofNat_eq_natCast,zpow_natCast] at hD
    rw [hD,bl1902 g ZkA K,hc,List.flatten_replicate_singleton]
  | negSucc K =>
    refine ⟨(c.1,!c.2),K + 1,?_⟩
    rw [zpow_negSucc,← inv_pow] at hD
    have hinv:g⁻¹.toWord = [(c.1,!c.2)] := by rw [FreeGroup.toWord_inv,hc]; rfl
    rw [hD,bl1902 g⁻¹ (bl188 g ZkA) (K + 1),
      hinv,List.flatten_replicate_singleton]
theorem bl1904 {m:ℕ} (n r:ℕ) (hr:1 ≤ r)
    (g D:FreeGroup (Fin m)) (hg:g.toWord.length = 1) (k:ℤ) (hD:D = g ^ k) :
    Ar12 n r 15 D ∧
      (∀ E:FreeGroup (Fin m),∀ x:Fin m × Bool,
        E.toWord = [x] ++ D.toWord → Ar12 n r 15 E) ∧
      (∀ E:FreeGroup (Fin m),∀ x:Fin m × Bool,
        E.toWord = D.toWord ++ [x] → Ar12 n r 15 E) := by
  obtain ⟨c,K,ZH⟩ := bl349 g D hg k hD
  exact bl957 n r hr D c K ZH
end ART
namespace ART
theorem bl831 {m:ℕ} (n:ℕ)
    (a:FreeGroup (Fin m)) (ha:a.toWord.length = 1) (u v t:ℕ)
    (hsum:u + v + t = n) :
    Ar7 n 1 (a ^ u) (a ^ v) (a⁻¹ ^ t) := by
  have jI (k:ℕ):Ar12 n 1 15 (a ^ k) :=
    (bl1904 n 1 le_rfl a (a ^ k) ha (k:ℤ)
      (zpow_natCast a k).symm).1
  have Yz:a⁻¹.toWord.length = 1 := by
    rw [FreeGroup.toWord_inv,FreeGroup.invRev_length]
    exact ha
  have zVv:Ar12 n 1 15 (a⁻¹ ^ t) :=
    (bl1904 n 1 le_rfl a⁻¹ (a⁻¹ ^ t) Yz (t:ℤ)
      (zpow_natCast a⁻¹ t).symm).1
  apply (bl832 n 1 _ _ _).mpr
  refine ⟨jI u,jI v,zVv,?_⟩
  have za2:a ^ u * a ^ v * (a⁻¹ ^ t)⁻¹ = a ^ n := by
    rw [← inv_pow,inv_inv,← pow_add,← pow_add,hsum]
  rw [za2]
  apply Subgroup.subset_normalClosure
  exact Set.mem_iUnion.mpr ⟨1,Set.mem_iUnion.mpr ⟨le_rfl,
    (bl945 n (a ^ n)).mpr ⟨a,ha,rfl⟩⟩⟩
theorem bl1269 {m:ℕ} (n:ℕ)
    (a:FreeGroup (Fin m)) (ha:a.toWord.length = 1) (u v t:ℕ)
    (hsum:u + v + t = n) :
    QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ 1,rankRels n i)) (a ^ u * a ^ v) =
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ 1,rankRels n i)) (a⁻¹ ^ t) := by
  apply QuotientGroup.eq_iff_div_mem.mpr
  have htri := bl831 n a ha u v t hsum
  have hmem := ((bl832 n 1 _ _ _).mp htri).2.2.2
  simpa only [div_eq_mul_inv] using hmem
theorem bl875 {α:Type*}
    (L R:List (α × Bool)) (a:α × Bool) (K:ℕ) (hK:0 < K)
    (hL:FreeGroup.IsReduced L) (hR:FreeGroup.IsReduced R)
    (ZQ:∀ x ∈ L.getLast?,x.1 ≠ a.1)
    (ZK:∀ x ∈ R.head?,a.1 ≠ x.1) :
    FreeGroup.IsReduced (L ++ List.replicate K a ++ R) := by
  have zDJ:FreeGroup.IsReduced (L ++ [a]) := by
    apply List.isChain_append.mpr
    refine ⟨hL,List.isChain_singleton a,?_⟩
    intro x hx y hy hgen
    have hy':y = a := by simpa only [List.head?_cons,Option.mem_def,Option.some.injEq] using hy.symm
    subst y
    exact False.elim (ZQ x hx hgen)
  have zxM:FreeGroup.IsReduced ([a] ++ R) := by
    apply List.isChain_append.mpr
    refine ⟨List.isChain_singleton a,hR,?_⟩
    intro x hx y hy hgen
    have hx':x = a := by simpa only [List.getLast?_singleton,Option.mem_def,Option.some.injEq] using hx.symm
    subst x
    exact False.elim (ZK y hy hgen)
  have jD := FreeGroup.IsReduced.append_overlap zDJ zxM (List.cons_ne_nil a [])
  have zvV := FreeGroup.IsReduced.append_flatten_replicate_append
    FreeGroup.IsCyclicallyReduced.singleton jD (by omega:K ≠ 0)
  simpa only [List.flatten_replicate_singleton] using zvV
theorem bl882 {α:Type*}
    (L R:List (α × Bool)) (a:α × Bool) (t:ℕ) (ht:0 < t)
    (hL:FreeGroup.IsReduced L) (hR:FreeGroup.IsReduced R)
    (ZQ:∀ x ∈ L.getLast?,x.1 ≠ a.1)
    (ZK:∀ x ∈ R.head?,a.1 ≠ x.1) :
    FreeGroup.IsReduced (L ++ List.replicate t (a.1,!a.2) ++ R) :=
  bl875 L R (a.1,!a.2) t ht hL hR ZQ ZK
end ART
namespace ART.RankOneSeamBounds
theorem bl1836 {ι:Type*} (P Q:List (ι × Bool)) (h:ℕ)
    (hP:∀ i b k,List.replicate k (i,b) <:+: P → k ≤ h)
    (hQ:∀ i b k,List.replicate k (i,b) <:+: Q → k ≤ h)
    (ZH6:∀ x ∈ P.getLast?,∀ y ∈ Q.head?,x.1 ≠ y.1) :
    ∀ i b k,List.replicate k (i,b) <:+: P ++ Q → k ≤ h := by
  intro i b k hsub
  rcases List.infix_append_iff_ne_nil.mp hsub with ZQ | ZK | jw
  · exact hP i b k ZQ
  · exact hQ i b k ZK
  · obtain ⟨L,R,hL,hR,heq,zJY,zJZ⟩ := jw
    obtain ⟨_,ZiG,ZiH⟩ := List.replicate_eq_append_iff.mp heq
    have ZCN:L.getLast hL = (i,b) :=
      (List.eq_replicate_iff.mp ZiG).2 _ (List.getLast_mem hL)
    have ZiI:R.head hR = (i,b) :=
      (List.eq_replicate_iff.mp ZiH).2 _ (List.head_mem hR)
    have Yf:P.getLast? = some (i,b) := by
      rw [List.getLast?_eq_some_getLast (zJY.ne_nil hL),← zJY.getLast hL,ZCN]
    have zdH:Q.head? = some (i,b) := by
      rw [List.head?_eq_some_head (zJZ.ne_nil hR),← zJZ.head hR,ZiI]
    exact False.elim (ZH6 (i,b) Yf (i,b) zdH rfl)
theorem bl1837 {ι:Type*}
    (P Q:List (ι × Bool)) (a:ι × Bool) (h t:ℕ) (ht:0 < t) (hth:t ≤ h)
    (hP:∀ i b k,List.replicate k (i,b) <:+: P → k ≤ h)
    (hQ:∀ i b k,List.replicate k (i,b) <:+: Q → k ≤ h)
    (ZQ:∀ x ∈ P.getLast?,x.1 ≠ a.1)
    (ZK:∀ x ∈ Q.head?,a.1 ≠ x.1) :
    ∀ i b k,List.replicate k (i,b) <:+: P ++ List.replicate t a ++ Q → k ≤ h := by
  have V6:∀ i b k,List.replicate k (i,b) <:+: List.replicate t a → k ≤ h := by
    intro i b k hk
    have hlen := hk.length_le
    simp only [List.length_replicate] at hlen
    exact hlen.trans hth
  have vN:∀ i b k,List.replicate k (i,b) <:+: P ++ List.replicate t a → k ≤ h := by
    apply bl1836 _ _ h hP V6
    intro x hx y hy
    have hya := List.eq_of_mem_replicate (List.mem_of_mem_head? hy)
    rw [hya]
    exact ZQ x hx
  apply bl1836 _ _ h vN hQ
  intro x hx y hy
  have zbv:List.replicate t a ≠ [] := by
    rw [ne_eq,List.replicate_eq_nil_iff]
    omega
  rw [List.getLast?_append_of_ne_nil _ zbv] at hx
  have hxa := List.eq_of_mem_replicate (List.mem_of_mem_getLast? hx)
  rw [hxa]
  exact ZK y hy
theorem bl1082 (n:ℕ) (hn:Odd n) (u v:ℕ)
    (hu:u ≤ n / 2) (hv:v ≤ n / 2) (zHm:n / 2 < u + v) :
    0 < n - u - v ∧ n - u - v ≤ n / 2 ∧ u + v + (n - u - v) = n := by
  have zpB := Nat.two_mul_div_two_add_one_of_odd hn
  omega
theorem bl1839 {ι:Type*}
    (P Q:List (ι × Bool)) (a:ι × Bool) (n u v:ℕ)
    (hpos:0 < u + v) (hsum:u + v ≤ n / 2)
    (hP:∀ i b k,List.replicate k (i,b) <:+: P → k ≤ n / 2)
    (hQ:∀ i b k,List.replicate k (i,b) <:+: Q → k ≤ n / 2)
    (ZQ:∀ x ∈ P.getLast?,x.1 ≠ a.1)
    (ZK:∀ x ∈ Q.head?,a.1 ≠ x.1) :
    ∀ i b k,List.replicate k (i,b) <:+:
      P ++ List.replicate u a ++ List.replicate v a ++ Q → k ≤ n / 2 := by
  have ZH:P ++ List.replicate u a ++ List.replicate v a ++ Q =
      P ++ List.replicate (u + v) a ++ Q := by
    rw [List.append_assoc P,List.replicate_append_replicate]
  rw [ZH]
  exact bl1837 P Q a (n / 2) (u + v) hpos hsum hP hQ ZQ ZK
theorem bl1838 {ι:Type*}
    (P Q:List (ι × Bool)) (a:ι × Bool) (n:ℕ) (hn:Odd n) (u v:ℕ)
    (hu:u ≤ n / 2) (hv:v ≤ n / 2) (zHm:n / 2 < u + v)
    (hP:∀ i b k,List.replicate k (i,b) <:+: P → k ≤ n / 2)
    (hQ:∀ i b k,List.replicate k (i,b) <:+: Q → k ≤ n / 2)
    (ZQ:∀ x ∈ P.getLast?,x.1 ≠ a.1)
    (ZK:∀ x ∈ Q.head?,a.1 ≠ x.1) :
    ∀ i b k,List.replicate k (i,b) <:+:
      P ++ List.replicate (n - u - v) (a.1,!a.2) ++ Q → k ≤ n / 2 := by
  obtain ⟨ht,hth,_⟩ := bl1082 n hn u v hu hv zHm
  exact bl1837 P Q (a.1,!a.2) (n / 2) (n - u - v)
    ht hth hP hQ ZQ ZK
theorem bl955 {ι:Type*} (a:ι × Bool) (k:ℕ) :
    FreeGroup.mk (List.replicate k a) = (FreeGroup.mk [a]) ^ k := by
  rw [FreeGroup.pow_mk,List.flatten_replicate_singleton]
set_option maxHeartbeats 800000 in
theorem bl1270 {m:ℕ}
    (n:ℕ) (P Q:List (Fin m × Bool)) (a:Fin m × Bool) (u v t:ℕ)
    (hsum:u + v + t = n) :
    QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ 1,ART.rankRels n i))
      (FreeGroup.mk (P ++ List.replicate u a ++ List.replicate v a ++ Q)) =
    QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ 1,ART.rankRels n i))
      (FreeGroup.mk (P ++ List.replicate t (a.1,!a.2) ++ Q)) := by
  let A:FreeGroup (Fin m) := FreeGroup.mk [a]
  have hA:A.toWord.length = 1 := by
    change (FreeGroup.mk [a]).toWord.length = 1
    rw [FreeGroup.toWord_mk,FreeGroup.IsReduced.reduce_eq FreeGroup.IsReduced.singleton]
    rfl
  have hinv:FreeGroup.mk [(a.1,!a.2)] = (FreeGroup.mk [a])⁻¹ := by
    rw [FreeGroup.inv_mk]
    rfl
  have jD := ART.bl1269 n A hA u v t hsum
  have jN := congrArg
    (fun z => QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ 1,ART.rankRels n i))
      (FreeGroup.mk P) * z *
        QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ 1,ART.rankRels n i)) (FreeGroup.mk Q)) jD
  simpa only [← FreeGroup.mul_mk,bl955,hinv,A,map_mul,
    mul_assoc] using jN
theorem bl1083 {m:ℕ}
    (n:ℕ) (hn:Odd n) (P Q:List (Fin m × Bool)) (a:Fin m × Bool) (u v:ℕ)
    (hu:u ≤ n / 2) (hv:v ≤ n / 2) (zHm:n / 2 < u + v)
    (z86:FreeGroup.IsReduced P) (zXD:FreeGroup.IsReduced Q)
    (hP:∀ i b k,List.replicate k (i,b) <:+: P → k ≤ n / 2)
    (hQ:∀ i b k,List.replicate k (i,b) <:+: Q → k ≤ n / 2)
    (ZQ:∀ x ∈ P.getLast?,x.1 ≠ a.1)
    (ZK:∀ x ∈ Q.head?,a.1 ≠ x.1) :
    FreeGroup.IsReduced (P ++ List.replicate (n - u - v) (a.1,!a.2) ++ Q) ∧
      (∀ i b k,List.replicate k (i,b) <:+:
        P ++ List.replicate (n - u - v) (a.1,!a.2) ++ Q → k ≤ n / 2) ∧
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ 1,ART.rankRels n i))
        (FreeGroup.mk (P ++ List.replicate u a ++ List.replicate v a ++ Q)) =
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ 1,ART.rankRels n i))
        (FreeGroup.mk (P ++ List.replicate (n - u - v) (a.1,!a.2) ++ Q)) := by
  obtain ⟨ht,_,hsum⟩ := bl1082 n hn u v hu hv zHm
  exact ⟨ART.bl882 P Q a (n - u - v) ht z86 zXD ZQ ZK,
    bl1838 P Q a n hn u v hu hv zHm hP hQ ZQ ZK,
    bl1270 n P Q a u v (n - u - v) hsum⟩
end ART.RankOneSeamBounds
namespace ART
theorem bl1879 {m:ℕ} (n:ℕ) (hn:Odd n)
    (A B p q X:FreeGroup (Fin m))
    (Vh:Ar85 n 0 A B p q X 1 1 1)
    (zF:∀ i b k,List.replicate k (i,b) <:+: p.toWord ++ q.toWord → k ≤ n / 2) :
    Ar85 n 1 A B p q X 1 1 1 := by
  obtain ⟨_,ZQ,ZK,hred,_⟩ := (bl1877 n 0 A B p q X 1 1 1).mp Vh
  have htri:Ar7 (m := m) n 1 1 1 1 := by
    apply (bl832 n 1 1 1 1).mpr
    refine ⟨bl859 n 1 15 (by omega),
      bl859 n 1 15 (by omega),
      bl859 n 1 15 (by omega),?_⟩
    simp only [one_mul,inv_one]
    exact Subgroup.one_mem _
  apply bl1878 n hn A B p q X 1 1 1 htri ZQ ZK hred
  · simpa only [FreeGroup.toWord_one,List.append_nil,List.nil_append] using hred
  · simpa only [FreeGroup.toWord_one,List.append_nil,List.nil_append] using zF
theorem bl447 {m:ℕ} (n:ℕ) (hn:Odd n)
    (A B:FreeGroup (Fin m)) (hA:A ∈ canonicalWords n 1) (hB:B ∈ canonicalWords n 1)
    (p₀ q₀ X:FreeGroup (Fin m)) (Vh:Ar85 n 0 A B p₀ q₀ X 1 1 1) :
    ∃ p q d₁ d₂ d₃:FreeGroup (Fin m),
      Ar85 n 1 A B p q X d₁ d₂ d₃ ∧
      p.toWord <+: p₀.toWord ∧ q.toWord <:+ q₀.toWord ∧
      (d₁ = 1 → d₂ = 1 → d₃ = 1) ∧
      (d₁ = 1 ∨ ∃ a:FreeGroup (Fin m),∃ k:ℕ,a.toWord.length = 1 ∧ d₁ = a ^ k) ∧
      (d₂ = 1 ∨ ∃ a:FreeGroup (Fin m),∃ k:ℕ,a.toWord.length = 1 ∧ d₂ = a ^ k) := by
  classical
  obtain ⟨_,Qj,VQ,hred,_⟩ :=
    (bl1877 n 0 A B p₀ q₀ X 1 1 1).mp Vh
  simp only [FreeGroup.toWord_one,List.append_nil] at Qj VQ hred
  have hU (i:Fin m) (b:Bool) (k:ℕ)
      (hk:List.replicate k (i,b) <:+: p₀.toWord):k ≤ n / 2 := by
    apply (bl107 n hn A).mp hA i b k
    apply hk.trans
    rw [Qj]
    exact List.infix_append_left
  have hV (i:Fin m) (b:Bool) (k:ℕ)
      (hk:List.replicate k (i,b) <:+: q₀.toWord):k ≤ n / 2 := by
    apply (bl107 n hn B).mp hB i b k
    apply hk.trans
    rw [VQ]
    exact List.infix_append_right
  by_cases zF:∀ i b k,List.replicate k (i,b) <:+:
      p₀.toWord ++ q₀.toWord → k ≤ n / 2
  · exact ⟨p₀,q₀,1,1,1,
      bl1879 n hn A B p₀ q₀ X Vh zF,
      List.prefix_refl _,List.suffix_refl _,fun _ _ => rfl,Or.inl rfl,Or.inl rfl⟩
  · have hbad := zF
    push Not at hbad
    obtain ⟨i,b,k,hsub,hk⟩ := hbad
    rcases List.infix_append_iff_ne_nil.mp hsub with ZH7 | ZH8 | jw
    · exact False.elim (not_le_of_gt hk (hU i b k ZH7))
    · exact False.elim (not_le_of_gt hk (hV i b k ZH8))
    · obtain ⟨L,R,hLn,hRn,vI,zJY,zJZ⟩ := jw
      obtain ⟨_,ZiG,ZiH⟩ := List.replicate_eq_append_iff.mp vI
      have ZCO:L.getLast hLn = (i,b) :=
        (List.eq_replicate_iff.mp ZiG).2 _ (List.getLast_mem hLn)
      have ZCP:R.head hRn = (i,b) :=
        (List.eq_replicate_iff.mp ZiH).2 _ (List.head_mem hRn)
      have Yf:p₀.toWord.getLast? = some (i,b) := by
        rw [List.getLast?_eq_some_getLast (zJY.ne_nil hLn),← zJY.getLast hLn,ZCO]
      have zdH:q₀.toWord.head? = some (i,b) := by
        rw [List.head?_eq_some_head (zJZ.ne_nil hRn),← zJZ.head hRn,ZCP]
      have hgen:∀ a ∈ p₀.toWord.getLast?,∀ c ∈ q₀.toWord.head?,a.1 = c.1 := by
        intro a ha c hc
        have ha':a = (i,b) := by
          simpa only [Yf,Option.mem_def,Option.some.injEq] using ha.symm
        have hc':c = (i,b) := by
          simpa only [zdH,Option.mem_def,Option.some.injEq] using hc.symm
        rw [ha',hc']
      obtain ⟨P,Q,c,u,v,hu,hv,hUP,hVQ,ZQ,ZK,hub,hvb⟩ :=
        RankOneSeamDecomposition.bl229 p₀.toWord q₀.toWord
          (n / 2) hred (zJY.ne_nil hLn) (zJZ.ne_nil hRn) hgen hU hV
      have z86:FreeGroup.IsReduced P := by
        have h := hred.left_of_append
        rw [hUP] at h
        exact h.left_of_append
      have zXD:FreeGroup.IsReduced Q := by
        have h := hred.right_of_append
        rw [hVQ] at h
        exact h.right_of_append
      have hPb (j:Fin m) (e:Bool) (s:ℕ)
          (hs:List.replicate s (j,e) <:+: P):s ≤ n / 2 := by
        apply hU j e s
        rw [hUP]
        exact hs.trans List.infix_append_left
      have hQb (j:Fin m) (e:Bool) (s:ℕ)
          (hs:List.replicate s (j,e) <:+: Q):s ≤ n / 2 := by
        apply hV j e s
        rw [hVQ]
        exact hs.trans List.infix_append_right
      have zHm:n / 2 < u + v := by
        by_contra q5
        apply zF
        rw [hUP,hVQ,← List.append_assoc]
        exact RankOneSeamBounds.bl1839 P Q c n u v
          (by omega) (by omega) hPb hQb ZQ ZK
      obtain ⟨ht,_,hsum⟩ := RankOneSeamBounds.bl1082 n hn u v hub hvb zHm
      obtain ⟨Vq,ZDF,_⟩ :=
        RankOneSeamBounds.bl1083 n hn P Q c u v hub hvb zHm
          z86 zXD hPb hQb ZQ ZK
      let p:FreeGroup (Fin m) := FreeGroup.mk P
      let q:FreeGroup (Fin m) := FreeGroup.mk Q
      let a:FreeGroup (Fin m) := FreeGroup.mk [c]
      have z0R:p.toWord = P := by rw [FreeGroup.toWord_mk,z86.reduce_eq]
      have zEY:q.toWord = Q := by rw [FreeGroup.toWord_mk,zXD.reduce_eq]
      have zJ0:a.toWord = [c] := by
        rw [FreeGroup.toWord_mk,FreeGroup.IsReduced.reduce_eq FreeGroup.IsReduced.singleton]
      have zlO:a.toWord.length = 1 := by rw [zJ0]; rfl
      have Vd:FreeGroup.IsCyclicallyReduced a.toWord := by
        rw [zJ0]
        exact FreeGroup.IsCyclicallyReduced.singleton
      have z58 (s:ℕ):(a ^ s).toWord = List.replicate s c := by
        rw [bl1902 a Vd,zJ0,List.flatten_replicate_singleton]
      have ZiM:(a⁻¹).toWord = [(c.1,!c.2)] := by
        rw [FreeGroup.toWord_inv,zJ0]
        rfl
      have z8v (s:ℕ):(a⁻¹ ^ s).toWord = List.replicate s (c.1,!c.2) := by
        rw [bl1902 a⁻¹ (bl188 a Vd),
          ZiM,List.flatten_replicate_singleton]
      refine ⟨p,q,a ^ u,a ^ v,a⁻¹ ^ (n - u - v),?_,?_,?_,?_,
        Or.inr ⟨a,u,zlO,rfl⟩,Or.inr ⟨a,v,zlO,rfl⟩⟩
      · apply bl1878 n hn
          A B p q X (a ^ u) (a ^ v) (a⁻¹ ^ (n - u - v))
          (bl831 n a zlO u v _ hsum)
        · rw [Qj,hUP,z0R,z58]
        · rw [VQ,hVQ,zEY,z58,List.append_assoc]
        · rw [z0R,zEY,z58,z58]
          rw [hUP,hVQ] at hred
          simpa only [List.append_assoc] using hred
        · rwa [z0R,zEY,z8v]
        · rwa [z0R,zEY,z8v]
      · rw [z0R,hUP]
        exact List.prefix_append _ _
      · rw [zEY,hVQ]
        exact List.suffix_append _ _
      · intro vN _
        have hlen := congrArg (fun z:FreeGroup (Fin m) => z.toWord.length) vN
        rw [z58,FreeGroup.toWord_one,List.length_replicate,List.length_nil] at hlen
        omega
end ART
namespace ART
theorem bl111 {m:ℕ} (n:ℕ) (hn:Odd n)
    (A b:FreeGroup (Fin m)) (hA:A ∈ canonicalWords n 1)
    (hsub:b.toWord <:+: A.toWord):b ∈ canonicalWords n 1 := by
  apply (bl107 n hn b).mpr
  intro i c k hrun
  exact (bl107 n hn A).mp hA i c k (hrun.trans hsub)
theorem bl108 {m:ℕ} (n:ℕ) (hn:Odd n)
    (A:FreeGroup (Fin m)) (hA:A ∈ canonicalWords n 1) :
    A⁻¹ ∈ canonicalWords n 1 := by
  apply (bl107 n hn A⁻¹).mpr
  intro i b k hrun
  have hinv := invRev_isInfix hrun
  rw [FreeGroup.toWord_inv,FreeGroup.invRev_invRev] at hinv
  simp only [FreeGroup.invRev,List.map_replicate,List.reverse_replicate] at hinv
  exact (bl107 n hn A).mp hA i (!b) k hinv
theorem rankOne_inv {m:ℕ} (n:ℕ) (hn:Odd n) (x:FreeGroup (Fin m)) :
    Ar108 n 1 x⁻¹ = (Ar108 n 1 x)⁻¹ := by
  have zsd := bl1227 n hn
    (RankOneRepresentatives.bl212 m n hn) x
  have hcan:Ar108 n 1 x ∈ canonicalWords n 1 :=
    (bl107 n hn _).mpr zsd.1
  have z2E := bl108 n hn _ hcan
  have hq:QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ 1,rankRels n i)) x⁻¹ =
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ 1,rankRels n i))
        (Ar108 n 1 x)⁻¹ := by
    rw [map_inv,map_inv,zsd.2]
  have heq := (bl1259 n hn x⁻¹ (Ar108 n 1 x)⁻¹).mpr hq
  rwa [rankOne_fixed n hn _ z2E] at heq
theorem bl1267 {m:ℕ} (n:ℕ) (hn:Odd n)
    (A:FreeGroup (Fin m)) (hA:A ∈ canonicalWords n 1)
    (a:FreeGroup (Fin m)) (Z4:a.toWord <+: A.toWord) :
    ∃ p d₁ d₃:FreeGroup (Fin m),Ar7 n 1 d₁ 1 d₃ ∧
      a.toWord = p.toWord ++ d₁.toWord ∧
      (Ar108 n 1 a).toWord = p.toWord ++ d₃.toWord := by
  have zWu := bl111 n hn A a hA Z4.isInfix
  have jI := bl859 (m := m) n 1 15 (by omega)
  refine ⟨a,1,1,(bl832 n 1 1 1 1).mpr
    ⟨jI,jI,jI,?_⟩,?_,?_⟩
  · simpa only [one_mul,inv_one] using
      (Subgroup.one_mem (Subgroup.normalClosure (⋃ i ≤ 1,rankRels (m := m) n i)))
  · simp only [FreeGroup.toWord_one,List.append_nil]
  · rw [rankOne_fixed n hn a zWu,FreeGroup.toWord_one,List.append_nil]
end ART
namespace ART
theorem bl804 {α:Type*} (a E:List α) (c:α)
    (ha:a ≠ []) (h:a ++ a ++ a <:+: c :: E):a ++ a <:+: E := by
  obtain ⟨L,R,ZH⟩ := h
  have Z4:L ++ a ≠ [] := by
    intro hnil
    exact ha (List.append_eq_nil_iff.mp hnil).2
  cases hp:L ++ a with
  | nil => exact False.elim (Z4 hp)
  | cons d P =>
    have heq:(d :: P) ++ (a ++ a) ++ R = c :: E := by
      simpa only [← hp,List.append_assoc] using ZH
    have XC := congrArg List.tail heq
    exact ⟨P,R,by simpa only [List.cons_append,List.tail_cons] using XC⟩
theorem bl805 {α:Type*} (a u:List α) (N:ℕ)
    (hu:u <:+: (List.replicate N a).flatten) (hlen:u.length ≤ a.length) :
    u <:+: a ++ a := by
  obtain ⟨P,Q,ha,hp⟩ := bl268 a u N hu
  have hcut:Q ++ P <+: (List.replicate (N + 1) (Q ++ P)).flatten := by
    simpa only [List.replicate_one,List.flatten_singleton] using
      bl756 (Q ++ P) (show 1 ≤ N + 1 by omega)
  have hup:u <+: Q ++ P := List.prefix_of_prefix_length_le hp hcut (by
    simpa only [ha,List.length_append,Nat.add_comm] using hlen)
  exact hup.isInfix.trans ⟨P,Q,by simp only [ha,List.append_assoc]⟩
theorem bl803 {α:Type*}
    (L a R u:List α) (N:ℕ) (hN:0 < N)
    (hu:u <:+: L ++ (List.replicate N a).flatten ++ R)
    (zqe:∀ P Q:List α,a = P ++ Q → ¬Q ++ P <:+: u) :
    u <:+: L ++ a ∨ u <:+: a ++ R ∨ u <:+: a ++ a := by
  have ZqL:¬a <:+: u := by
    simpa only [List.nil_append,List.append_nil] using zqe [] a rfl
  have vN:a <+: (List.replicate N a).flatten := by
    simpa only [List.replicate_one,List.flatten_singleton] using
      bl756 a (show 1 ≤ N by omega)
  have Yf:a <:+ L ++ (List.replicate N a).flatten := by
    rw [show N = (N - 1) + 1 by omega,List.replicate_succ',List.flatten_append,
      List.flatten_singleton]
    simpa only [List.append_assoc] using
      (List.suffix_append (L ++ (List.replicate (N - 1) a).flatten) a)
  rcases List.infix_append_iff.mp hu with ZQ | ZK | jw
  · rcases List.infix_append_iff.mp ZQ with hL | ZA | jw
    · exact Or.inl (hL.trans List.infix_append_left)
    · have q5:u.length < a.length := by
        by_contra hlen
        obtain ⟨P,Q,ha,Z4⟩ :=
          bl269 a u N ZA (by omega)
        exact zqe P Q ha Z4.isInfix
      exact Or.inr (Or.inr (bl805 a u N ZA q5.le))
    · obtain ⟨u₁,u₂,vI,hu₁,hu₂⟩ := jw
      have q5:u₂.length < a.length := by
        by_contra hlen
        have hap:a <+: u₂ := List.prefix_of_prefix_length_le vN hu₂ (by omega)
        apply ZqL
        rw [vI]
        exact hap.isInfix.trans List.infix_append_right
      have hu₂a:u₂ <+: a := List.prefix_of_prefix_length_le hu₂ vN q5.le
      obtain ⟨P,hP⟩ := hu₁
      obtain ⟨Q,hQ⟩ := hu₂a
      exact Or.inl ⟨P,Q,by simp only [vI,← hP,← hQ,List.append_assoc]⟩
  · exact Or.inr (Or.inl (ZK.trans List.infix_append_right))
  · obtain ⟨u₁,u₂,vI,hu₁,hu₂⟩ := jw
    have q5:u₁.length < a.length := by
      by_contra hlen
      have has:a <:+ u₁ := List.suffix_of_suffix_length_le Yf hu₁ (by omega)
      apply ZqL
      rw [vI]
      exact has.isInfix.trans List.infix_append_left
    have hu₁a:u₁ <:+ a := List.suffix_of_suffix_length_le hu₁ Yf q5.le
    obtain ⟨P,hP⟩ := hu₁a
    obtain ⟨Q,hQ⟩ := hu₂
    exact Or.inr (Or.inl ⟨P,Q,by simp only [vI,← hP,← hQ,List.append_assoc]⟩)
theorem bl177 {α:Type*}
    (a:List α) (c:α) (k:ℕ) (hnon:¬∀ x ∈ a,x = c)
    (P Q:List α) (ha:a = P ++ Q):¬Q ++ P <:+: List.replicate k c := by
  intro hsub
  apply hnon
  intro x hx
  have ZkD:x ∈ Q ++ P := by
    simpa only [ha,List.mem_append,or_comm] using hx
  exact List.eq_of_mem_replicate (hsub.subset ZkD)
theorem bl83 {α:Type*} (L a R:List α) (B N:ℕ)
    (hN:0 < N) (hnon:∀ c,¬∀ x ∈ a,x = c)
    (ZQ:∀ c k,List.replicate k c <:+: L ++ a → k ≤ B)
    (ZA:∀ c k,List.replicate k c <:+: a ++ a → k ≤ B)
    (ZK:∀ c k,List.replicate k c <:+: a ++ R → k ≤ B)
    (c:α) (k:ℕ) (hsub:List.replicate k c <:+:
      L ++ (List.replicate N a).flatten ++ R):k ≤ B := by
  rcases bl803 L a R (List.replicate k c) N hN hsub
    (bl177 a c k (hnon c)) with
      hL | hR | v9
  · exact ZQ c k hL
  · exact ZK c k hR
  · exact ZA c k v9
end ART
namespace ART
theorem bl1872 {α:Type*} [DecidableEq α]
    (L a R:FreeGroup α) (N:ℕ)
    (hred:FreeGroup.IsReduced
      (L.toWord ++ (List.replicate N a.toWord).flatten ++ R.toWord)) :
    (L * a ^ N * R).toWord =
      L.toWord ++ (List.replicate N a.toWord).flatten ++ R.toWord := by
  have hmk:FreeGroup.mk
      (L.toWord ++ (List.replicate N a.toWord).flatten ++ R.toWord) = L * a ^ N * R := by
    rw [← FreeGroup.mul_mk,← FreeGroup.mul_mk,← FreeGroup.pow_mk,
      FreeGroup.mk_toWord,FreeGroup.mk_toWord,FreeGroup.mk_toWord]
  rw [← hmk,FreeGroup.toWord_mk]
  exact hred.reduce_eq
theorem rankOne_extend {m:ℕ} (n:ℕ) (hn:Odd n)
    (a:FreeGroup (Fin m)) (ha:IsPrimitive a)
    (hnot:a ^ n ∉ (⋃ i ≤ 1,rankRels n i))
    (L₁ R₁ L₂ R₂:FreeGroup (Fin m))
    (hred₁:FreeGroup.IsReduced
      (L₁.toWord ++ (List.replicate 15 a.toWord).flatten ++ R₁.toWord))
    (hred₂:FreeGroup.IsReduced
      (L₂.toWord ++ (List.replicate 15 a.toWord).flatten ++ R₂.toWord))
    (hcan₁:L₁ * a ^ 15 * R₁ ∈ canonicalWords n 1)
    (hcan₂:L₂ * a ^ 15 * R₂ ∈ canonicalWords n 1)
    (N:ℕ) (hN:15 ≤ N) :
    L₁ * a ^ N * R₂ ∈ canonicalWords n 1 ∧
      FreeGroup.IsReduced
        (L₁.toWord ++ (List.replicate N a.toWord).flatten ++ R₂.toWord) := by
  have ZwX:∀ c,¬∀ x ∈ a.toWord,x = c := by
    intro c hall
    have hrep:a.toWord = List.replicate a.toWord.length c :=
      List.eq_replicate_iff.mpr ⟨rfl,hall⟩
    have vF:(FreeGroup.mk [c]) ^ a.toWord.length = a := by
      rw [FreeGroup.pow_mk,List.flatten_replicate_singleton,← hrep,FreeGroup.mk_toWord]
    have zlO:a.toWord.length = 1 := ha.exponent_eq_one vF
    exact hnot (Set.mem_iUnion.mpr ⟨1,Set.mem_iUnion.mpr ⟨le_rfl,
      (bl945 n (a ^ n)).mpr ⟨a,zlO,rfl⟩⟩⟩)
  have hred := bl879 a.toWord L₁.toWord R₁.toWord L₂.toWord R₂.toWord
    (fun h => ha.ne_one (FreeGroup.toWord_eq_nil_iff.mp h)) hred₁ hred₂ N hN
  refine ⟨?_,hred⟩
  apply (bl107 n hn _).mpr
  intro i b k hrun
  rw [bl1872 L₁ a R₂ N hred] at hrun
  have hbound₁ := (bl107 n hn _).mp hcan₁
  have hbound₂ := (bl107 n hn _).mp hcan₂
  rw [bl1872 L₁ a R₁ 15 hred₁] at hbound₁
  rw [bl1872 L₂ a R₂ 15 hred₂] at hbound₂
  have vN:a.toWord <+: (List.replicate 15 a.toWord).flatten := by
    simpa only [List.replicate_one,List.flatten_singleton] using
      bl756 a.toWord (show 1 ≤ 15 by omega)
  have ZQ:L₁.toWord ++ a.toWord <:+:
      L₁.toWord ++ (List.replicate 15 a.toWord).flatten ++ R₁.toWord := by
    exact ((List.prefix_append_right_inj L₁.toWord).mpr vN).isInfix.trans
      List.infix_append_left
  have v9:a.toWord ++ a.toWord <:+:
      L₁.toWord ++ (List.replicate 15 a.toWord).flatten ++ R₁.toWord := by
    have hp := bl756 a.toWord (show 2 ≤ 15 by omega)
    have htwo:(List.replicate 2 a.toWord).flatten = a.toWord ++ a.toWord := by
      simp only [List.replicate_succ,List.replicate_zero,List.flatten_cons,
        List.flatten_nil,List.append_nil]
    rw [htwo] at hp
    exact hp.isInfix.trans ⟨L₁.toWord,R₁.toWord,rfl⟩
  have ZK:a.toWord ++ R₂.toWord <:+:
      L₂.toWord ++ (List.replicate 15 a.toWord).flatten ++ R₂.toWord := by
    have zLy:(List.replicate 15 a.toWord).flatten =
        (List.replicate 14 a.toWord).flatten ++ a.toWord := by
      rw [show 15 = 14 + 1 by rfl,List.replicate_succ',List.flatten_append,
        List.flatten_singleton]
    refine ⟨L₂.toWord ++ (List.replicate 14 a.toWord).flatten,[],?_⟩
    rw [zLy]
    simp only [List.append_nil,List.append_assoc]
  exact bl83 L₁.toWord a.toWord R₂.toWord (n / 2) N
    (by omega) ZwX
    (fun c t ht => hbound₁ c.1 c.2 t (ht.trans ZQ))
    (fun c t ht => hbound₁ c.1 c.2 t (ht.trans v9))
    (fun c t ht => hbound₂ c.1 c.2 t (ht.trans ZK)) (i,b) k hrun
end ART
namespace ART
theorem bl1780 (m n:ℕ)
    {zC:ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hm:2 ≤ m) (hn:Odd n) (zF:557 ≤ n) (i r:ℕ)
    (hi:1 ≤ i) (hir:i < r)
    (qO:∀ j,j ≤ r - 1 → Ar38 m n j zC)
    (x y:FreeGroup (Fin m)) (hx:x ^ n ∈ rankRels n i) (hy:y ^ n ∈ rankRels n r)
    (c:List (Fin m × Bool)) (hcx:c <+: (x ^ n).toWord) (hcy:c <+: (y ^ n).toWord) :
    c.length < 2 * y.toWord.length := by
  have zoO:0 < n := by omega
  obtain ⟨zSK,zp0⟩ := bl1803 n i zoO hi x hx
  obtain ⟨z0Q,zxJ⟩ := bl1803 n r zoO (by omega) y hy
  have ZCQ := bl1776 n r zoO (by omega) (y ^ n) hy
  have hxy:x ≠ y := by
    intro hxy
    exact ZCQ (Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨by omega,
      by simpa only [hxy] using hx⟩⟩)
  have Yr := bl142 x y zSK z0Q zp0 zxJ
    hxy n zoO c hcx hcy
  by_cases hi₁:i = 1
  · subst i
    obtain ⟨a,zlO,hpow⟩ := (bl945 n (x ^ n)).mp hx
    have hxa:x = a := pow_left_injective (by omega:n ≠ 0) hpow
    have zkm:x.toWord.length = 1 := by rw [hxa]; exact zlO
    simp only [zkm,Nat.gcd_one_left] at Yr
    omega
  · have hi₂:2 ≤ i := by omega
    have hsum:c.length < x.toWord.length + y.toWord.length := Yr.trans_le (Nat.sub_le _ _)
    by_contra qQ
    have hlong':2 * y.toWord.length ≤ c.length := le_of_not_gt qQ
    have z8q:y.toWord.length < x.toWord.length := by omega
    have ZH9 := bl186 n r zoO (by omega) y hy
    have z8w:Ar10 n (i - 1) y :=
      ZH9.mono_rank_of_core qO (by omega)
    have z8x:y ^ n ∉ (⋃ j ≤ i,rankRels n j) := by
      intro zbZ
      obtain ⟨j,hj⟩ := Set.mem_iUnion.mp zbZ
      obtain ⟨hji,hyj⟩ := Set.mem_iUnion.mp hj
      exact ZCQ (Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr ⟨by omega,hyj⟩⟩)
    have hYY:y.toWord ++ y.toWord <+: (y ^ n).toWord := by
      rw [bl1902 y zxJ n]
      have heq:(List.replicate 2 y.toWord).flatten = y.toWord ++ y.toWord := by
        simp only [List.replicate_succ,List.replicate_zero,List.flatten_cons,
          List.flatten_nil,List.append_nil]
      have hp := bl756 y.toWord (show 2 ≤ n by omega)
      rw [heq] at hp
      exact hp
    have hYYc:y.toWord ++ y.toWord <+: c :=
      List.prefix_of_prefix_length_le hYY hcy (by simpa only [List.length_append,two_mul] using hlong')
    have hYYx:y.toWord ++ y.toWord <+: (List.replicate n x.toWord).flatten := by
      rw [← bl1902 x zp0 n]
      exact hYYc.trans hcx
    have zks (a:FreeGroup (Fin m)) (hsub:Ar9 a y) :
        Ar9 a x := by
      obtain ⟨k,hocc⟩ := (bl840 a y).mp hsub
      have hlen := hocc.length_le
      rw [List.length_rotate] at hlen
      exact bl841 n
        (hsub.power_isInfix_double.trans hYYx.isInfix) (hlen.trans z8q.le)
    by_cases hiEq:i = 2
    · subst i
      obtain ⟨a,ha,Vd,_,Zw4⟩ := bl330
        m n hm hn zF (qO 1 (by omega)) y z0Q z8w z8x
      obtain ⟨b,_,_,hpow,_,tP⟩ := (bl946 n (x ^ n)).mp hx
      have hxb:x = b := pow_left_injective (by omega:n ≠ 0) hpow
      rw [← hxb] at tP
      exact tP a Vd ha.ne_one (zks a Zw4)
    · obtain ⟨a,ha,Vd,ZiD,Zw4⟩ := bl572
        m n hm hn zF i (by omega) (qO (i - 1) (by omega)) y z0Q z8w z8x
      exact bl1005 n i zoO hi a x ZiD hx
        (zks a Zw4)
theorem bl1785 (m n:ℕ)
    {zC:ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hm:2 ≤ m) (hn:Odd n) (zF:557 ≤ n) (r:ℕ)
    (qO:∀ j,j ≤ r - 1 → Ar38 m n j zC)
    (i:ℕ) (hi:1 ≤ i) (hir:i ≤ r)
    (x y:FreeGroup (Fin m)) (hx:x ^ n ∈ rankRels n i) (hy:y ^ n ∈ rankRels n r)
    (c:List (Fin m × Bool)) (hcx:c <+: (x ^ n).toWord) (hcy:c <+: (y ^ n).toWord) :
    (i < r → c.length < 2 * y.toWord.length) ∧
      (i = r → x ≠ y → x.toWord.length ≤ y.toWord.length →
        c.length < min (16 * x.toWord.length) (2 * y.toWord.length)) := by
  constructor
  · intro hlt
    exact bl1780 m n hm hn zF i r hi hlt qO x y hx hy c hcx hcy
  · intro heq hxy hlen
    subst i
    exact bl1784 n r (by omega) hi x y hx hy hxy hlen c hcx hcy
end ART
namespace ART.RankOnePowers
theorem bl997 {ι:Type*} [DecidableEq ι]
    {G:ι → Type*} [∀ i,Group (G i)] [∀ i,DecidableEq (G i)]
    (L:List (Σ i,G i)) (hL:∀ l ∈ L,l.2 ≠ 1)
    (hc:L.IsChain (fun a b => a.1 ≠ b.1)) :
    (Monoid.CoprodI.Word.equiv (L.map (fun l => Monoid.CoprodI.of l.2)).prod).toList = L := by
  let w:Monoid.CoprodI.Word G := ⟨L,hL,hc⟩
  exact congrArg Monoid.CoprodI.Word.toList (Monoid.CoprodI.Word.equiv.apply_symm_apply w)
theorem bl996 {ι:Type*} [DecidableEq ι]
    {G:ι → Type*} [∀ i,Group (G i)] [∀ i,DecidableEq (G i)]
    (w:Monoid.CoprodI.Word G)
    (zac:∀ a ∈ w.toList.getLast?,∀ b ∈ w.toList.head?,a.1 ≠ b.1)
    (k:ℕ) :
    (Monoid.CoprodI.Word.equiv (w.prod ^ k)).toList =
      (List.replicate k w.toList).flatten := by
  have zg1:(((List.replicate k w.toList).flatten).map
      (fun l => Monoid.CoprodI.of l.2)).prod = w.prod ^ k := by
    rw [List.map_flatten,List.map_replicate,List.prod_flatten,
      List.map_replicate,List.prod_replicate]
    rfl
  rw [← zg1]
  apply bl997
  · intro l hl
    obtain ⟨L,hL,hl⟩ := List.mem_flatten.mp hl
    have hLw:L = w.toList := List.eq_of_mem_replicate hL
    subst L
    exact w.ne_one l hl
  · by_cases hw:w.toList = []
    · simp only [hw,List.flatten_replicate_nil,List.isChain_nil]
    · have hnil:[] ∉ List.replicate k w.toList := by
        intro zcB
        exact hw (List.eq_of_mem_replicate zcB).symm
      apply (List.isChain_flatten hnil).mpr
      constructor
      · intro L hL
        have hLw:L = w.toList := List.eq_of_mem_replicate hL
        subst L
        exact w.chain_ne
      · exact List.isChain_replicate_of_rel k zac
theorem bl66 {ι:Type*} [DecidableEq ι]
    (n:ℕ) (w:Monoid.CoprodI.Word (fun _:ι => Multiplicative (ZMod n)))
    (zac:∀ a ∈ w.toList.getLast?,∀ b ∈ w.toList.head?,a.1 ≠ b.1)
    (k:ℕ) :
    ((((Monoid.CoprodI.Word.equiv (w.prod ^ k)).toList.map
      (fun l => FreeGroup.of l.1 ^ l.2.toAdd.valMinAbs)).prod).toWord) =
      (List.replicate k (((w.toList.map
        (fun l => FreeGroup.of l.1 ^ l.2.toAdd.valMinAbs)).prod).toWord)).flatten := by
  rw [RankOneNormalForms.bl1869,
    bl996 w zac k,
    List.map_flatten,List.map_replicate,List.flatten_flatten,
    List.map_replicate,← RankOneNormalForms.bl1869 n w]
theorem bl685
    {ι:Type*} [DecidableEq ι] {G:ι → Type*}
    [∀ i,Group (G i)] [∀ i,DecidableEq (G i)]
    (w:Monoid.CoprodI.Word G) (a b:Σ i,G i) (V:List (Σ i,G i))
    (zWZ:w.toList = a :: (V ++ [b])) (hab:a.1 = b.1) :
    ∃ v:Monoid.CoprodI.Word G,
      IsConj w.prod v.prod ∧ v.toList.length < w.toList.length := by
  rcases a with ⟨i,a⟩
  rcases b with ⟨j,b⟩
  dsimp only at hab
  subst j
  have hne (l:Σ i,G i) (hl:l ∈ V):l.2 ≠ 1 := by
    apply w.ne_one l
    rw [zWZ]
    exact List.mem_cons_of_mem _ (List.mem_append_left _ hl)
  have zj9:(V ++ [(⟨i,b⟩:Σ i,G i)]).IsChain (fun a b => a.1 ≠ b.1) := by
    have h := w.chain_ne
    rw [zWZ] at h
    exact h.tail
  have zg1:w.prod = Monoid.CoprodI.of a *
      (V.map (fun l => Monoid.CoprodI.of l.2)).prod * Monoid.CoprodI.of b := by
    change (w.toList.map _).prod = _
    rw [zWZ,List.map_cons,List.map_append,List.prod_cons,List.prod_append,
      List.map_singleton,List.prod_singleton,mul_assoc]
  by_cases hba:b * a = 1
  · let v:Monoid.CoprodI.Word G := ⟨V,hne,zj9.left_of_append⟩
    refine ⟨v,?_,?_⟩
    · apply isConj_iff.mpr
      refine ⟨(Monoid.CoprodI.of a)⁻¹,?_⟩
      rw [zg1]
      simp only [mul_assoc,inv_mul_cancel_left,inv_inv,← map_mul,hba,map_one,mul_one]
      rfl
    · change V.length < w.toList.length
      rw [zWZ,List.length_cons,List.length_append,List.length_singleton]
      omega
  · have hc:(V ++ [(⟨i,b * a⟩:Σ i,G i)]).IsChain (fun a b => a.1 ≠ b.1) := by
      apply List.isChain_append.mpr
      refine ⟨zj9.left_of_append,List.isChain_singleton _,?_⟩
      intro x hx y hy
      have hy':y = ⟨i,b * a⟩ := by
        simpa only [List.head?_cons,Option.mem_def,Option.some.injEq] using hy.symm
      subst y
      exact (List.isChain_append.mp zj9).2.2 x hx ⟨i,b⟩ (by simp)
    let v:Monoid.CoprodI.Word G := ⟨V ++ [⟨i,b * a⟩],by
      intro l hl
      rcases List.mem_append.mp hl with hl | hl
      · exact hne l hl
      · have hl':l = ⟨i,b * a⟩ := List.mem_singleton.mp hl
        subst l
        exact hba,hc⟩
    refine ⟨v,?_,?_⟩
    · apply isConj_iff.mpr
      refine ⟨(Monoid.CoprodI.of a)⁻¹,?_⟩
      rw [zg1]
      change _ = ((V ++ [(⟨i,b * a⟩:Σ i,G i)]).map
        (fun l => Monoid.CoprodI.of l.2)).prod
      rw [List.map_append,List.prod_append,List.map_singleton,List.prod_singleton]
      simp only [mul_assoc,inv_mul_cancel_left,inv_inv,map_mul]
    · change (V ++ [_]).length < w.toList.length
      rw [zWZ,List.length_cons,List.length_append,List.length_singleton,
        List.length_append,List.length_singleton]
      omega
theorem bl267
    {ι:Type*} [DecidableEq ι] {G:ι → Type*}
    [∀ i,Group (G i)] [∀ i,DecidableEq (G i)]
    (n:ℕ) (zvL:∀ i (x:G i),x ^ n = 1)
    (w:Monoid.CoprodI.Word G) (hnon:w.prod ^ n ≠ 1) :
    ∃ v:Monoid.CoprodI.Word G,IsConj w.prod v.prod ∧
      ∀ a ∈ v.toList.getLast?,∀ b ∈ v.toList.head?,a.1 ≠ b.1 := by
  suffices h:∀ L:ℕ,∀ w:Monoid.CoprodI.Word G,
      w.toList.length = L → w.prod ^ n ≠ 1 →
        ∃ v:Monoid.CoprodI.Word G,IsConj w.prod v.prod ∧
          ∀ a ∈ v.toList.getLast?,∀ b ∈ v.toList.head?,a.1 ≠ b.1 from
    h w.toList.length w rfl hnon
  intro L
  induction L using Nat.strong_induction_on with
  | h L ih =>
    intro w hlen hnon
    cases hL:w.toList with
    | nil =>
      have hp:w.prod = 1 := by
        change (w.toList.map _).prod = 1
        rw [hL,List.map_nil,List.prod_nil]
      exact False.elim (hnon (by rw [hp,one_pow]))
    | cons a T =>
      rcases List.eq_nil_or_concat T with hT | ⟨V,b,hT⟩
      · have hp:w.prod = Monoid.CoprodI.of a.2 := by
          change (w.toList.map _).prod = _
          rw [hL,hT,List.map_cons,List.map_nil,List.prod_cons,
            List.prod_nil,mul_one]
        exact False.elim (hnon (by rw [hp,← map_pow,zvL a.1 a.2,map_one]))
      · have zWZ:w.toList = a :: (V ++ [b]) := by
          simpa only [List.concat_eq_append,hT] using hL
        by_cases hab:a.1 ≠ b.1
        · refine ⟨w,IsConj.refl _,?_⟩
          have zdH:w.toList.head? = some a := by rw [zWZ]; rfl
          have Yf:w.toList.getLast? = some b := by
            rw [zWZ,← List.cons_append,List.getLast?_append]
            rfl
          intro x hx y hy
          have hx':x = b := by
            simpa only [Yf,Option.mem_def,Option.some.injEq] using hx.symm
          have hy':y = a := by
            simpa only [zdH,Option.mem_def,Option.some.injEq] using hy.symm
          subst x
          subst y
          exact Ne.symm hab
        · obtain ⟨v,hwv,zgl⟩ :=
            bl685 w a b V zWZ (not_not.mp hab)
          have Zw5:v.prod ^ n ≠ 1 := by
            intro hv
            have hc := IsConj.pow n hwv
            rw [hv] at hc
            exact hnon (isConj_one_left.mp hc)
          obtain ⟨z,hvz,hz⟩ := ih v.toList.length (by omega) v rfl Zw5
          exact ⟨z,hwv.trans hvz,hz⟩
theorem bl178 (n:ℕ) (x:Multiplicative (ZMod n)):x ^ n = 1 := by
  apply Multiplicative.ext
  simp only [toAdd_pow,toAdd_one,nsmul_eq_mul,ZMod.natCast_self,zero_mul]
theorem bl220 {ι:Type*} [DecidableEq ι]
    (n:ℕ)
    (φ:FreeGroup ι →* Monoid.CoprodI (fun _:ι => Multiplicative (ZMod n)))
    (hφ:∀ i:ι,φ (FreeGroup.of i) =
      Monoid.CoprodI.of (i := i) (Multiplicative.ofAdd 1))
    (g:Monoid.CoprodI (fun _:ι => Multiplicative (ZMod n)))
    (hg:g ^ n ≠ 1) :
    ∃ b:FreeGroup ι,IsConj g (φ b) ∧
      FreeGroup.IsCyclicallyReduced b.toWord ∧
      ∀ k:ℕ,
        ((((Monoid.CoprodI.Word.equiv (φ (b ^ k))).toList.map
          (fun l => FreeGroup.of l.1 ^ l.2.toAdd.valMinAbs)).prod).toWord) =
            (List.replicate k b.toWord).flatten := by
  have zg1:(Monoid.CoprodI.Word.equiv g).prod = g :=
    Monoid.CoprodI.Word.equiv.symm_apply_apply g
  obtain ⟨w,hgw,zac⟩ := bl267 n
    (fun _ => bl178 n) (Monoid.CoprodI.Word.equiv g)
      (by rwa [zg1])
  rw [zg1] at hgw
  let b:FreeGroup ι :=
    (w.toList.map (fun l => FreeGroup.of l.1 ^ l.2.toAdd.valMinAbs)).prod
  have hφb:φ b = w.prod := RankOneNormalForms.bl919 n φ hφ w
  have v7 (k:ℕ) :
      ((((Monoid.CoprodI.Word.equiv (φ (b ^ k))).toList.map
        (fun l => FreeGroup.of l.1 ^ l.2.toAdd.valMinAbs)).prod).toWord) =
          (List.replicate k b.toWord).flatten := by
    rw [map_pow,hφb]
    exact bl66 n w zac k
  refine ⟨b,?_,?_,v7⟩
  · rwa [hφb]
  · have hred := FreeGroup.isReduced_toWord (x :=
        ((Monoid.CoprodI.Word.equiv (φ (b ^ 2))).toList.map
          (fun l => FreeGroup.of l.1 ^ l.2.toAdd.valMinAbs)).prod)
    rw [v7 2] at hred
    apply bl190 b.toWord _ hred
    simpa only [List.replicate_succ,List.replicate_zero,List.flatten_cons,
      List.flatten_nil,List.append_nil] using List.infix_refl (b.toWord ++ b.toWord)
theorem bl223 {ι:Type*} [DecidableEq ι]
    (n:ℕ)
    (φ:FreeGroup ι →* Monoid.CoprodI (fun _:ι => Multiplicative (ZMod n)))
    (hφ:∀ i:ι,φ (FreeGroup.of i) =
      Monoid.CoprodI.of (i := i) (Multiplicative.ofAdd 1))
    (g:Monoid.CoprodI (fun _:ι => Multiplicative (ZMod n)))
    (hg:g ^ n ≠ 1) :
    ∃ b:FreeGroup ι,IsConj g (φ b) ∧
      FreeGroup.IsCyclicallyReduced b.toWord ∧
      ∀ k:ℕ,(((Monoid.CoprodI.Word.equiv (φ (b ^ k))).toList.map
        (fun l => FreeGroup.of l.1 ^ l.2.toAdd.valMinAbs)).prod) = b ^ k := by
  obtain ⟨b,Tk,hcyc,v7⟩ := bl220 n φ hφ g hg
  refine ⟨b,Tk,hcyc,?_⟩
  intro k
  have h := congrArg FreeGroup.mk (v7 k)
  simpa only [FreeGroup.mk_toWord,← FreeGroup.pow_mk] using h
end ART.RankOnePowers
namespace ART
theorem bl116 (m n:ℕ)
    {zC:ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)} (_hm:2 ≤ m) (_hn:Odd n)
    (_hbound:557 ≤ n) (r:ℕ) (qO:Ar38 m n r zC) (a:FreeGroup (Fin m)) (ha:IsPrimitive a)
    (hcyc:FreeGroup.IsCyclicallyReduced a.toWord)
    (hnot:a ^ n ∉ (⋃ i ≤ r,rankRels n i))
    (A R Y Z:FreeGroup (Fin m)) (K Mbase t:ℕ)
    (v7:∀ M,Mbase ≤ M → (Ar108 n r (a ^ M * R)).toWord =
      Y.toWord ++ (List.replicate (M - K) a.toWord).flatten ++ Z.toWord)
    (hZ:QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r,rankRels n i)) Z =
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r,rankRels n i)) (a ^ t * R)) :
    ∃ K' M₀:ℕ,∃ W:FreeGroup (Fin m),t ≤ K' ∧
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r,rankRels n i)) W =
        QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r,rankRels n i)) (A * a ^ (K' - t)) ∧
      ∀ M,M₀ ≤ M → (Ar108 n r (A * a ^ M * R)).toWord =
        W.toWord ++ (List.replicate (M - K') a.toWord).flatten ++ Z.toWord := by
  let h := qO
  let f := QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r,rankRels (m := m) n i))
  let A₀ := Ar108 n r A
  let M₀ := Mbase + K + t + A₀.toWord.length + 90
  let K' := M₀ - 15
  let B := Ar108 n r (a ^ M₀ * R)
  let U := Y.toWord ++ (List.replicate (M₀ - K - 30) a.toWord).flatten
  have ZCR:Mbase ≤ M₀ := by dsimp only [M₀]; omega
  have z3J:K + 30 + A₀.toWord.length ≤ M₀ := by dsimp only [M₀]; omega
  have hMt:t + 30 ≤ M₀ := by dsimp only [M₀]; omega
  have jv:0 < a.toWord.length := List.length_pos_iff.mpr
    (fun hw => ha.ne_one (FreeGroup.toWord_eq_nil_iff.mp hw))
  have hmul:M₀ - K - 30 ≤ (M₀ - K - 30) * a.toWord.length := by
    simpa only [Nat.mul_one] using
      Nat.mul_le_mul_left (M₀ - K - 30) (show 1 ≤ a.toWord.length by omega)
  have q5:A₀.toWord.length ≤ U.length := by
    simp [U]
    omega
  have VQ:B.toWord = U ++ (List.replicate 15 a.toWord).flatten ++
      ((List.replicate 15 a.toWord).flatten ++ Z.toWord) := by
    rw [v7 M₀ ZCR]
    rw [show M₀ - K = (M₀ - K - 30) + 15 + 15 by omega]
    simp only [U,List.replicate_add,List.flatten_append,List.append_assoc]
  have XC := bl1134 h A₀ B
    (bl1219 h A) (bl1219 h (a ^ M₀ * R)) a ha hnot U
      ((List.replicate 15 a.toWord).flatten ++ Z.toWord) VQ q5
  obtain ⟨Wraw,ZCS⟩ := XC
  let C := Ar108 n r (A₀ * B)
  have ZIa:FreeGroup.IsReduced Wraw := by
    have hc:FreeGroup.IsReduced
        (Wraw ++ ((List.replicate 15 a.toWord).flatten ++ Z.toWord)) := by
      rw [ZCS]
      exact FreeGroup.isReduced_toWord
    exact hc.left_of_append
  let W := FreeGroup.mk Wraw
  have zI3:W.toWord = Wraw := by rw [FreeGroup.toWord_mk,ZIa.reduce_eq]
  have XF:C.toWord = W.toWord ++ (List.replicate 15 a.toWord).flatten ++ Z.toWord := by
    rw [zI3,List.append_assoc]
    exact ZCS.symm
  have ZiN:C = W * a ^ 15 * Z := by
    simpa only [← bl1902 a hcyc 15,← FreeGroup.mul_mk,
      FreeGroup.mk_toWord] using congrArg FreeGroup.mk XF
  have hmem:W * a ^ 15 * Z ∈ canonicalWords n r := by
    rw [← ZiN]
    exact bl1219 h (A₀ * B)
  have hred:FreeGroup.IsReduced
      (W.toWord ++ (List.replicate 15 a.toWord).flatten ++ Z.toWord) := by
    rw [← XF]
    exact FreeGroup.isReduced_toWord
  have ZqM:f C = f (A * a ^ M₀ * R) := by
    have hc := bl1231 h (A₀ * B)
    have hA₀ := bl1231 h A
    have hB := bl1231 h (a ^ M₀ * R)
    change f C = f (A₀ * B) at hc
    change f A₀ = f A at hA₀
    change f B = f (a ^ M₀ * R) at hB
    rw [map_mul,hA₀,hB,← map_mul] at hc
    simpa only [mul_assoc] using hc
  have hZ':f Z = f (a ^ t * R) := hZ
  have zg1:f W * f a ^ (15 + t) = f A * f a ^ M₀ := by
    apply mul_right_cancel (b := f R)
    rw [ZiN,map_mul,map_mul,hZ',map_mul] at ZqM
    simpa only [map_mul,map_pow,pow_add,mul_assoc] using ZqM
  have hK't:t ≤ K' := by dsimp only [K']; omega
  have ZqN:f W = f (A * a ^ (K' - t)) := by
    have vI:M₀ = (K' - t) + (15 + t) := by dsimp only [K']; omega
    have heq:f W * f a ^ (15 + t) = (f A * f a ^ (K' - t)) * f a ^ (15 + t) := by
      calc
        _ = f A * f a ^ M₀ := zg1
        _ = _ := by rw [vI,pow_add,mul_assoc]
    simpa only [map_mul,map_pow] using mul_right_cancel heq
  refine ⟨K',M₀,W,hK't,ZqN,?_⟩
  intro M hM
  have hN:15 ≤ M - K' := by dsimp only [K']; omega
  obtain ⟨hnew,zPK⟩ := h.extend a ha hnot W Z W Z hred hred hmem hmem (M - K') hN
  have heq:f (W * a ^ (M - K') * Z) = f (A * a ^ M * R) := by
    rw [map_mul,map_mul,ZqN,hZ']
    simp only [map_mul,map_pow]
    calc
      f A * f a ^ (K' - t) * f a ^ (M - K') * (f a ^ t * f R) =
          (f A * (f a ^ (K' - t) * f a ^ (M - K') * f a ^ t)) * f R := by
        simp only [mul_assoc]
      _ = (f A * f a ^ (K' - t + (M - K') + t)) * f R := by rw [pow_add,pow_add]
      _ = _ := by rw [show K' - t + (M - K') + t = M by omega]
  have hcan:Ar108 n r (A * a ^ M * R) = W * a ^ (M - K') * Z :=
    ((h.classify _ _).mpr heq.symm).trans (h.fixed _ hnew)
  rw [hcan,FreeGroup.toWord_mul,FreeGroup.toWord_mul,
    bl1902 a hcyc (M - K'),
    FreeGroup.IsReduced.reduce_eq zPK.left_of_append,zPK.reduce_eq]
theorem bl122 (m n:ℕ)
    {zC:ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)} (hm:2 ≤ m) (hn:Odd n)
    (zF:557 ≤ n) (r:ℕ) (qO:∀ j,j ≤ r → Ar38 m n j zC) (a:FreeGroup (Fin m)) (ha:IsPrimitive a)
    (hcyc:FreeGroup.IsCyclicallyReduced a.toWord)
    (hnot:a ^ n ∉ (⋃ i ≤ r,rankRels n i))
    (hocc:∃ A ∈ canonicalWords n r,
      (List.replicate 15 a.toWord).flatten <:+: A.toWord)
    (L R:FreeGroup (Fin m)) :
    ∃ K M₀:ℕ,∃ W Z:FreeGroup (Fin m),
      ∀ M,M₀ ≤ M → (Ar108 n r (L * a ^ M * R)).toWord =
        W.toWord ++ (List.replicate (M - K) a.toWord).flatten ++ Z.toWord := by
  let h := (qO r le_rfl)
  have zUL := bl826 (qO) a hnot
  have Zw6:∃ A ∈ canonicalWords n r,
      (List.replicate 15 a⁻¹.toWord).flatten <:+: A.toWord := by
    obtain ⟨A,hA,hsub⟩ := hocc
    refine ⟨A⁻¹,bl103 h A hA,?_⟩
    simpa only [bl818,FreeGroup.toWord_inv] using invRev_isInfix hsub
  obtain ⟨Y₀,Z₀,_,hZ₀,_,_,hshape₀⟩ := bl124
    m n hm hn zF r qO a⁻¹ ha.inv (bl188 a hcyc) zUL Zw6
  have jD:∀ M,60 ≤ M → (Ar108 n r (a⁻¹ ^ M * 1)).toWord =
      Y₀.toWord ++ (List.replicate (M - 30) a⁻¹.toWord).flatten ++ Z₀.toWord := by
    intro M hM
    simpa only [mul_one] using hshape₀ M hM
  have ZCT :
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r,rankRels n i)) Z₀ =
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r,rankRels n i)) (a⁻¹ ^ 15 * 1) := by
    simpa only [mul_one] using hZ₀
  obtain ⟨K₁,M₁,W₁,hK₁,hW₁,hshape₁⟩ := bl116
    m n hm hn zF r (qO r le_rfl) a⁻¹ ha.inv (bl188 a hcyc) zUL
      R⁻¹ 1 Y₀ Z₀ 30 60 15 jD ZCT
  have ZK:∀ M,M₁ ≤ M → (Ar108 n r (a ^ M * R)).toWord =
      Z₀⁻¹.toWord ++ (List.replicate (M - K₁) a.toWord).flatten ++ W₁⁻¹.toWord := by
    intro M hM
    rw [show a ^ M * R = (R⁻¹ * a⁻¹ ^ M * 1)⁻¹ by
      simp only [mul_one,mul_inv_rev,inv_pow,inv_inv]]
    rw [h.inv,FreeGroup.toWord_inv,hshape₁ M hM]
    simp only [FreeGroup.invRev_append,bl818,
      FreeGroup.toWord_inv,FreeGroup.invRev_invRev,List.append_assoc]
  have Zw7 :
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r,rankRels n i)) W₁⁻¹ =
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r,rankRels n i)) (a ^ (K₁ - 15) * R) := by
    rw [map_inv,hW₁,← map_inv,mul_inv_rev,inv_pow,inv_inv,inv_inv]
  obtain ⟨K₂,M₂,W₂,_,_,hshape₂⟩ := bl116
    m n hm hn zF r (qO r le_rfl) a ha hcyc hnot L R Z₀⁻¹ W₁⁻¹ K₁ M₁ (K₁ - 15) ZK Zw7
  exact ⟨K₂,M₂,W₂,W₁⁻¹,hshape₂⟩
theorem bl1131 (m n:ℕ)
    {zC:ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)} (hm:2 ≤ m) (hn:Odd n)
    (zF:557 ≤ n) (r:ℕ) (qO:∀ j,j ≤ r → Ar38 m n j zC) (a b x L R:FreeGroup (Fin m))
    (ha:IsPrimitive a) (hcyc:FreeGroup.IsCyclicallyReduced a.toWord)
    (k:ℕ) (hk:0 < k) (vF:b = a ^ k)
    (hnot:a ^ n ∉ (⋃ i ≤ r,rankRels n i))
    (hocc:∃ A ∈ canonicalWords n r,
      (List.replicate 15 a.toWord).flatten <:+: A.toWord)
    (Kold Mbase:ℕ)
    (zdR:∀ M,Mbase ≤ M →
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r,rankRels n i)) (x ^ M) =
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r,rankRels n i))
        (L * b ^ (M - Kold) * R)) :
    ∃ K M₀:ℕ,∃ W Z:FreeGroup (Fin m),
      ∀ M,M₀ ≤ M → (Ar108 n r (x ^ M)).toWord =
        W.toWord ++ (List.replicate (M - K) b.toWord).flatten ++ Z.toWord := by
  obtain ⟨J,N₀,W,Z,jN⟩ := bl122
    m n hm hn zF r qO a ha hcyc hnot hocc L R
  let K := Kold + J
  let M₀ := max Mbase (Kold + J + N₀ + 60)
  let d := k * J - J
  have hkJ:J ≤ k * J := by
    simpa only [one_mul] using Nat.mul_le_mul_right J (show 1 ≤ k by omega)
  have hexp (M:ℕ) (hM:M₀ ≤ M):k * (M - Kold) - J = d + k * (M - K) := by
    have qG:Kold + J ≤ M := (by
      have h := (le_max_right Mbase (Kold + J + N₀ + 60)).trans hM
      omega)
    have vI:M - Kold = J + (M - K) := by dsimp only [K]; omega
    rw [vI,Nat.mul_add]
    dsimp only [d]
    omega
  have hN (M:ℕ) (hM:M₀ ≤ M):N₀ ≤ k * (M - Kold) := by
    have qG := (le_max_right Mbase (Kold + J + N₀ + 60)).trans hM
    have hmul:M - Kold ≤ k * (M - Kold) := by
      simpa only [one_mul] using
        Nat.mul_le_mul_right (M - Kold) (show 1 ≤ k by omega)
    omega
  have zYT (M:ℕ) (hM:M₀ ≤ M):(Ar108 n r (x ^ M)).toWord =
      W.toWord ++ (List.replicate (k * (M - Kold) - J) a.toWord).flatten ++ Z.toWord := by
    have hcan := (((qO r le_rfl)).classify _ _).mpr
      (zdR M ((le_max_left Mbase _).trans hM))
    rw [hcan,vF,← pow_mul]
    exact jN _ (hN M hM)
  have zbV:FreeGroup.IsReduced
      (((W.toWord ++ (List.replicate d a.toWord).flatten) ++
        (List.replicate (k * (M₀ - K)) a.toWord).flatten) ++ Z.toWord) := by
    have hw := zYT M₀ le_rfl
    rw [hexp M₀ le_rfl,List.replicate_add,List.flatten_append] at hw
    have hr := FreeGroup.isReduced_toWord (x := Ar108 n r (x ^ M₀))
    rw [hw] at hr
    simpa only [List.append_assoc] using hr
  let W' := FreeGroup.mk (W.toWord ++ (List.replicate d a.toWord).flatten)
  have hW':W'.toWord = W.toWord ++ (List.replicate d a.toWord).flatten := by
    rw [FreeGroup.toWord_mk,FreeGroup.IsReduced.reduce_eq zbV.left_of_append.left_of_append]
  refine ⟨K,M₀,W',Z,?_⟩
  intro M hM
  rw [zYT M hM,hexp M hM,List.replicate_add,List.flatten_append,hW',vF,
    bl757 a hcyc k (M - K)]
  simp only [List.append_assoc]
end ART
namespace ART
theorem bl1266 (m n:ℕ) (hm:2 ≤ m) (hn:Odd n)
    (zF:557 ≤ n)
    {zC:ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (qO:∀ j,j ≤ 1 → Ar38 m n j zC)
    (x:FreeGroup (Fin m))
    (hx:x ^ n ∉ Subgroup.normalClosure (⋃ i ≤ 1,rankRels n i)) :
    ∃ K M₀:ℕ,∃ W Z b:FreeGroup (Fin m),
      (∀ M,M₀ ≤ M → (Ar108 n 1 (x ^ M)).toWord =
        W.toWord ++ (List.replicate (M - K) b.toWord).flatten ++ Z.toWord) ∧
      IsConj (QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ 1,rankRels n i)) x)
        (QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ 1,rankRels n i)) b) := by
  let N := Subgroup.normalClosure (⋃ i ≤ 1,rankRels (m := m) n i)
  let q := QuotientGroup.mk' N
  let φ:FreeGroup (Fin m) →* Monoid.CoprodI
      (fun _:Fin m => Multiplicative (ZMod n)) :=
    FreeGroup.lift (fun i => Monoid.CoprodI.of (i := i) (Multiplicative.ofAdd 1))
  have hφ:∀ i:Fin m,φ (FreeGroup.of i) =
      Monoid.CoprodI.of (i := i) (Multiplicative.ofAdd 1) :=
    fun _ => FreeGroup.lift_apply_of
  obtain ⟨e,he⟩ := RankOneQuotient.bl448 m n
  have heq (z:FreeGroup (Fin m)):e (q z) = φ z := he z
  have hxn:q (x ^ n) ≠ 1 := by
    intro h
    exact hx ((QuotientGroup.eq_one_iff (x ^ n)).mp h)
  have hφxn:(φ x) ^ n ≠ 1 := by
    intro h
    apply hxn
    apply e.injective
    rw [heq,map_one,map_pow,h]
  obtain ⟨b,Tk,zad,zoi⟩ :=
    RankOnePowers.bl223 n φ hφ (φ x) hφxn
  have ZiO:IsConj (q x) (q b) := by
    rw [← heq x,← heq b] at Tk
    have h := e.symm.toMonoidHom.map_isConj Tk
    simpa only [MulEquiv.coe_toMonoidHom,
      MulEquiv.symm_apply_apply] using h
  have hbn:q (b ^ n) ≠ 1 := by
    intro hb
    have h := IsConj.pow n ZiO
    rw [← map_pow,← map_pow,hb] at h
    exact hxn (isConj_one_left.mp h)
  have hbne:b ≠ 1 := by
    intro hb
    apply hbn
    rw [hb,one_pow,map_one]
  obtain ⟨a,k,ha,hk,vF⟩ := bl431 b hbne
  have Vd := bl189 a k hk (vF ▸ zad)
  have hnot:a ^ n ∉ (⋃ i ≤ 1,rankRels n i) := by
    intro h
    have han:q (a ^ n) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure h)
    apply hbn
    have hp:b ^ n = (a ^ n) ^ k := by
      rw [vF,← pow_mul,← pow_mul,Nat.mul_comm k n]
    rw [hp,map_pow,han,one_pow]
  have hb15:b ^ 15 ∈ canonicalWords n 1 := by
    rw [rankOne_image m n hn]
    refine ⟨b ^ 15,?_⟩
    rw [bl1226 n hn]
    exact zoi 15
  have hocc:∃ A ∈ canonicalWords n 1,
      (List.replicate 15 a.toWord).flatten <:+: A.toWord := by
    refine ⟨b ^ 15,hb15,?_⟩
    have hp:(b ^ 15).toWord = (List.replicate (k * 15) a.toWord).flatten := by
      rw [vF,← pow_mul,bl1902 a Vd]
    rw [hp]
    exact (bl756 a.toWord (by omega:15 ≤ k * 15)).isInfix
  obtain ⟨c,hc⟩ := isConj_iff.mp ZiO
  obtain ⟨L,hL⟩ := QuotientGroup.mk'_surjective N c⁻¹
  have z2I:q x = q L * q b * (q L)⁻¹ := by
    rw [hL,inv_inv,← hc]
    simp only [mul_assoc,inv_mul_cancel_left,inv_mul_cancel,mul_one]
  have zdR (M:ℕ) (_hM:0 ≤ M) :
      q (x ^ M) = q (L * b ^ (M - 0) * L⁻¹) := by
    rw [Nat.sub_zero,map_pow,z2I,conj_pow,
      map_mul,map_mul,map_pow,map_inv]
  obtain ⟨K,M₀,W,Z,v7⟩ := bl1131
    m n hm hn zF 1 qO a b x L L⁻¹ ha Vd k hk vF hnot hocc 0 0 zdR
  exact ⟨K,M₀,W,Z,b,v7,ZiO⟩
end ART
namespace ART
theorem bl1238 (m n:ℕ) (hm:2 ≤ m)
    (hn:Odd n) (zF:557 ≤ n)
    (zC:ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (Vh:Ar38 m n 0 zC)
    (yQ:∀ A ∈ canonicalWords n 1,∀ B ∈ canonicalWords n 1,
      let (p,q,X,d₁,d₂,d₃) := zC 1 A B
      Ar85 n 1 A B p q X d₁ d₂ d₃ ∧
        (let (p₀,q₀,X₀,e₁,e₂,e₃) := zC 0 A B
        X = X₀ ∧ p.toWord <+: p₀.toWord ∧ q.toWord <:+ q₀.toWord ∧
          (d₁ = e₁ → d₂ = e₂ → d₃ = e₃))) :
    Ar38 m n 1 zC := by
  have zP:∀ j,j ≤ 1 - 1 → Ar38 m n j zC := by
    intro j hj
    have Zqd:j = 0 := by omega
    subst j
    exact Vh
  refine {
    pf_image := rankOne_image m n hn
    pf_nested := ?_
    pf_rel_inv := bl1782 n 1 (by omega) (by omega) zP
    pf_rel_rotate := bl1783 m n hm hn zF 1 (by omega) zP
    pf_rel_disjoint := ?_
    pf_rel_zero := ?_
    pf_rel_power := ?_
    pf_immediate := ?_
    pf_smallCancellation := bl1785 m n hm hn zF 1 zP
    pf_fixed := rankOne_fixed n hn
    pf_inv := rankOne_inv n hn
    pf_classify := bl1259 n hn
    pf_subword_ne_one := bl1274 n hn
    pf_triangle := ?_
    pf_triangle_zero := ?_
    pf_extend := rankOne_extend n hn
    pf_prefix_triangle := bl1267 n hn }
  · intro _ x _
    rw [bl114]
    exact Set.mem_univ x
  · intro i hi
    exact bl1781 n (by omega) i 1 hi
  · intro ZoZ
    omega
  · intro _ x hx
    exact bl1775 n 1 (by omega) (by omega) x hx
  · intro _ x _ ZV
    exact bl1263 n hn x ZV
  · intro A hA B hB
    exact ⟨(yQ A hA B hB).1,fun _ => (yQ A hA B hB).2⟩
  · intro ZoZ
    omega
theorem bl1243 (m n:ℕ) (hm:2 ≤ m) (hn:Odd n)
    (zF:557 ≤ n)
    {zC:ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (Vh:Ar38 m n 0 zC)
    (hone:Ar38 m n 1 zC):RankHypotheses m n 1 zC := by
  refine { toAr38 := hone,pf_powers := ?_ }
  apply bl1266 m n hm hn zF
  intro j hj
  by_cases Zqd:j = 0
  · subst j
    exact Vh
  · have ZJd:j = 1 := by omega
    subst j
    exact hone
end ART
namespace ART
theorem bl445 (m n:ℕ) (hm:2 ≤ m) (hn:Odd n)
    (zF:557 ≤ n)
    (zC:ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (Vh:RankHypotheses m n 0 zC) :
    ∃ next,next 0 = zC 0 ∧
      (∀ i,i ≤ 1 → RankHypotheses m n i next) ∧
      (∀ A ∈ canonicalWords n 1,∀ B ∈ canonicalWords n 1,
        let (_,_,_,d₁,d₂,_) := next 1 A B
        (d₁ = 1 ∨ ∃ a:FreeGroup (Fin m),∃ k:ℕ,a.toWord.length = 1 ∧ d₁ = a ^ k) ∧
        (d₂ = 1 ∨ ∃ a:FreeGroup (Fin m),∃ k:ℕ,a.toWord.length = 1 ∧ d₂ = a ^ k)) := by
  classical
  have zua:∀ A ∈ canonicalWords n 1,∀ B ∈ canonicalWords n 1,
      ∃ t:FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
          FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m),
        let (p,q,X,d₁,d₂,d₃) := t
        Ar85 n 1 A B p q X d₁ d₂ d₃ ∧
          (let (p₀,q₀,X₀,e₁,e₂,e₃) := zC 0 A B;
            X = X₀ ∧ p.toWord <+: p₀.toWord ∧ q.toWord <:+ q₀.toWord ∧
              (d₁ = e₁ → d₂ = e₂ → d₃ = e₃)) ∧
          (d₁ = 1 ∨ ∃ a:FreeGroup (Fin m),∃ k:ℕ,
            a.toWord.length = 1 ∧ d₁ = a ^ k) ∧
          (d₂ = 1 ∨ ∃ a:FreeGroup (Fin m),∃ k:ℕ,
            a.toWord.length = 1 ∧ d₂ = a ^ k) := by
    intro A hA B hB
    rcases zWv:zC 0 A B with ⟨p₀,q₀,X,e₁,e₂,e₃⟩
    have hz := Vh.triangle_zero rfl A B
    rw [zWv] at hz
    obtain ⟨rfl,rfl,rfl⟩ := hz
    have hA₀:A ∈ canonicalWords n 0 := by rw [bl114]; exact Set.mem_univ A
    have hB₀:B ∈ canonicalWords n 0 := by rw [bl114]; exact Set.mem_univ B
    have XM := (Vh.triangle A hA₀ B hB₀).1
    rw [zWv] at XM
    obtain ⟨p,q,d₁,d₂,d₃,htri,hp,hq,hcoh,hd₁,hd₂⟩ :=
      bl447 n hn A B hA hB p₀ q₀ X XM
    refine ⟨(p,q,X,d₁,d₂,d₃),?_⟩
    exact ⟨htri,⟨rfl,hp,hq,hcoh⟩,hd₁,hd₂⟩
  choose t ht using zua
  let next:ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) :=
    fun r A B => if r = 1 then
      if hA:A ∈ canonicalWords n 1 then
        if hB:B ∈ canonicalWords n 1 then t A hA B hB else zC r A B
      else zC r A B
    else zC r A B
  have zGG:next 0 = zC 0 := by
    funext A B
    simp only [next,show (0:ℕ) ≠ 1 by omega,ite_false]
  have zPL:RankHypotheses m n 0 next := by
    apply Vh.congr_upto
    intro i hi
    have hi₀:i = 0 := by omega
    subst i
    exact zGG.symm
  have yQ:∀ A ∈ canonicalWords n 1,∀ B ∈ canonicalWords n 1,
      let (p,q,X,d₁,d₂,d₃) := next 1 A B
      Ar85 n 1 A B p q X d₁ d₂ d₃ ∧
        (let (p₀,q₀,X₀,e₁,e₂,e₃) := next 0 A B;
          X = X₀ ∧ p.toWord <+: p₀.toWord ∧ q.toWord <:+ q₀.toWord ∧
            (d₁ = e₁ → d₂ = e₂ → d₃ = e₃)) := by
    intro A hA B hB
    have hs := ht A hA B hB
    simpa only [next,if_pos rfl,dif_pos hA,dif_pos hB,
      ite_true,dite_true,show (0:ℕ) ≠ 1 by omega,ite_false] using And.intro hs.1 hs.2.1
  have qO := bl1238 m n hm hn zF next
    zPL.toAr38 yQ
  have hone := bl1243 m n hm hn zF
    zPL.toAr38 qO
  refine ⟨next,zGG,?_,?_⟩
  · intro i hi
    by_cases hi₀:i = 0
    · subst i
      exact zPL
    · have hi₁:i = 1 := by omega
      subst i
      exact hone
  · intro A hA B hB
    have hs := ht A hA B hB
    simpa only [next,if_pos rfl,dif_pos hA,dif_pos hB,
      ite_true,dite_true] using And.intro hs.2.2.1 hs.2.2.2
end ART
namespace ART
theorem bl446 (m n:ℕ):∃ zC,RankHypotheses m n 0 zC := by
  classical
  choose p q X XM using bl706 m n
  let zC:ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) :=
    fun _ A B => (p A B,q A B,X A B,1,1,1)
  have htri:Ar7 (m := m) n 0 1 1 1 := by
    apply (bl832 n 0 1 1 1).mpr
    refine ⟨bl859 n 0 15 (by omega),
      bl859 n 0 15 (by omega),
      bl859 n 0 15 (by omega),?_⟩
    simp only [one_mul,inv_one]
    exact Subgroup.one_mem _
  refine ⟨zC,{ toAr38 := {
    pf_image := ?_,pf_nested := ?_,pf_rel_inv := ?_,pf_rel_rotate := ?_,
    pf_rel_disjoint := ?_,pf_rel_zero := ?_,pf_rel_power := ?_,pf_immediate := ?_,
    pf_smallCancellation := ?_,pf_fixed := ?_,pf_inv := ?_,pf_classify := ?_,
    pf_subword_ne_one := ?_,pf_triangle := ?_,pf_triangle_zero := ?_,
    pf_extend := ?_,pf_prefix_triangle := ?_ },pf_powers := ?_ }⟩
  · ext x
    simp [bl114,bl1235]
  · intro Vh
    omega
  · intro x hx
    rw [relators_zero] at hx ⊢
    simpa only [Set.mem_singleton_iff,inv_eq_one] using hx
  · intro x hx k
    rw [relators_zero,Set.mem_singleton_iff] at hx
    rw [hx,FreeGroup.toWord_one,List.rotate_nil,relators_zero,Set.mem_singleton_iff]
    rfl
  · intro i hi
    omega
  · intro _
    exact relators_zero m n
  · intro Vh
    omega
  · intro Vh
    omega
  · intro i hi ZIE
    omega
  · intro x _
    exact bl1235 n x
  · intro x
    rw [bl1235,bl1235]
  · intro x y
    rw [bl1235,bl1235]
    have hiff:QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ 0,rankRels n i)) x =
        QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ 0,rankRels n i)) y ↔ x = y := by
      change (QuotientGroup.mk' _ x = QuotientGroup.mk' _ y) ↔ _
      constructor
      · intro hxy
        have hmem := QuotientGroup.eq_iff_div_mem.mp hxy
        rw [bl1279,Subgroup.mem_bot,div_eq_one] at hmem
        exact hmem
      · exact congrArg (QuotientGroup.mk' _)
    exact hiff.symm
  · intro A _ b hb _ hmem
    rw [bl1279,Subgroup.mem_bot] at hmem
    exact hb hmem
  · intro A _ B _
    dsimp only [zC]
    refine ⟨XM A B,?_⟩
    intro Vh
    omega
  · intro _ A B
    exact ⟨rfl,rfl,rfl⟩
  · intro a ha _ L₁ R₁ L₂ R₂ hred₁ hred₂ _ _ N hN
    refine ⟨?_,bl879 a.toWord L₁.toWord R₁.toWord L₂.toWord R₂.toWord
      (fun h => ha.ne_one (FreeGroup.toWord_eq_nil_iff.mp h)) hred₁ hred₂ N hN⟩
    rw [bl114]
    exact Set.mem_univ _
  · intro A _ a _
    refine ⟨a,1,1,htri,?_,?_⟩
    · simp only [FreeGroup.toWord_one,List.append_nil]
    · rw [bl1235,FreeGroup.toWord_one,List.append_nil]
  · intro a _
    obtain ⟨W,Z,b,zAh,Tk⟩ := bl293 a
    refine ⟨0,1,W,Z,b,?_,(QuotientGroup.mk' _).map_isConj Tk⟩
    intro M hM
    rw [bl1235,Nat.sub_zero]
    exact zAh M hM
end ART
namespace ART
theorem bl419 {m n r:ℕ}
    (x b:FreeGroup (Fin m))
    (v7:∃ K M₀:ℕ,∃ W Z:FreeGroup (Fin m),
      ∀ M,M₀ ≤ M → (Ar108 n r (x ^ M)).toWord =
        W.toWord ++ (List.replicate (M - K) b.toWord).flatten ++ Z.toWord)
    (N:ℕ) :
    ∃ M,(List.replicate N b.toWord).flatten <:+:
      (Ar108 n r (x ^ M)).toWord := by
  obtain ⟨K,M₀,W,Z,v7⟩ := v7
  let M := max M₀ (K + N)
  have qG:N ≤ M - K := by
    have hKN:K + N ≤ M := le_max_right _ _
    omega
  have Z4 := bl756 b.toWord qG
  exact ⟨M,Z4.isInfix.trans ⟨W.toWord,Z.toWord,
    (v7 M (le_max_left _ _)).symm⟩⟩
theorem bl1544 (m n:ℕ)
    {zC:ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (_hm:2 ≤ m) (_hn:Odd n) (_hbound:557 ≤ n) (r:ℕ)
    (qO:Ar38 m n r zC) (A b:FreeGroup (Fin m))
    (v7:∃ K M₀:ℕ,∃ W Z:FreeGroup (Fin m),
      ∀ M,M₀ ≤ M → (Ar108 n r (A ^ M)).toWord =
        W.toWord ++ (List.replicate (M - K) b.toWord).flatten ++ Z.toWord) :
    IsConj (QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r,rankRels n i)) A)
      (QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r,rankRels n i)) b) := by
  obtain ⟨K,M₀,W,Z,v7⟩ := v7
  apply bl834 _ _
    (QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r,rankRels n i)) W)
    (QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r,rankRels n i)) Z) K M₀
  intro M hM
  have zbb:Ar108 n r (A ^ M) = W * b ^ (M - K) * Z := by
    simpa only [← FreeGroup.mul_mk,← FreeGroup.pow_mk,FreeGroup.mk_toWord] using
      congrArg FreeGroup.mk (v7 M hM)
  have zdR := congrArg
    (QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r,rankRels n i))) zbb
  rw [bl1231 qO,
    map_pow,map_mul,map_mul,map_pow] at zdR
  exact zdR
end ART
namespace ART
theorem bl1138 {m:ℕ}
    (H:Subgroup (FreeGroup (Fin m))) [H.Normal] (n:ℕ)
    (x y c:FreeGroup (Fin m)) (hc:IsPrimitive c) (hcn:c ^ n ∈ H)
    (s:ℕ) (hs:s ≠ 0) (Tk:IsConj y (c ^ s)) (hxy:Commute x y):x ^ n ∈ H := by
  obtain ⟨g,hg⟩ := isConj_iff.mp Tk
  let x' := g * x * g⁻¹
  have zxC:Commute x' (c ^ s) := by
    have h := hxy.map (MulAut.conj g)
    simpa only [MulAut.conj_apply,hg] using h
  have hxc := bl145 x' c s hs zxC
  obtain ⟨u,hu⟩ := Subgroup.mem_zpowers_iff.mp
    ((bl143 x' c hc).mp hxc)
  have hmem:x' ^ n ∈ H := by
    rw [← hu]
    have heq:(c ^ u) ^ n = (c ^ n) ^ u := by
      calc
        _ = (c ^ u) ^ (n:ℤ) := (zpow_natCast _ n).symm
        _ = (c ^ (n:ℤ)) ^ u := zpow_comm c u (n:ℤ)
        _ = _ := by rw [zpow_natCast]
    rw [heq]
    exact H.zpow_mem hcn u
  have ZCU:IsConj x x' := isConj_iff.mpr ⟨g,rfl⟩
  exact bl1140 H x x' n ((QuotientGroup.mk' H).map_isConj ZCU) hmem
theorem bl1139 {m:ℕ}
    (H:Subgroup (FreeGroup (Fin m))) [H.Normal] (n:ℕ)
    (b v c:FreeGroup (Fin m)) (hb:b ≠ 1)
    (zad:FreeGroup.IsCyclicallyReduced b.toWord)
    (ZiP:FreeGroup.IsCyclicallyReduced v.toWord)
    (hc:IsPrimitive c) (hcn:c ^ n ∈ H)
    (s:ℕ) (hs:s ≠ 0) (Tk:IsConj v (c ^ s))
    (zks:∀ q:ℕ,∃ N:ℕ,(List.replicate q b.toWord).flatten <:+:
      (List.replicate N v.toWord).flatten):b ^ n ∈ H := by
  let q := b.toWord.length + v.toWord.length
  obtain ⟨N,hsub⟩ := zks q
  obtain ⟨P,Q,hv,hpre⟩ := bl268 v.toWord
    (List.replicate q b.toWord).flatten N hsub
  let y:FreeGroup (Fin m) := FreeGroup.mk (Q ++ P)
  have z8y := bl187 P Q (by rw [← hv]; exact ZiP)
  have zLS:y.toWord = Q ++ P := by rw [FreeGroup.toWord_mk,z8y.isReduced.reduce_eq]
  have zxJ:FreeGroup.IsCyclicallyReduced y.toWord := by rw [zLS]; exact z8y
  have j9:1 ≤ b.toWord.length := List.length_pos_iff.mpr
    (fun h => hb (FreeGroup.toWord_eq_nil_iff.mp h))
  have hmul:q ≤ q * b.toWord.length := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left q j9
  have zA5:y.toWord.length = v.toWord.length := by
    rw [zLS,hv,List.length_append,List.length_append,Nat.add_comm]
  let k := max q (N + 1)
  have ZIb:(List.replicate q b.toWord).flatten <+: (b ^ k).toWord := by
    rw [bl1902 b zad k]
    exact bl756 _ (le_max_left _ _)
  have ZIc:(List.replicate q b.toWord).flatten <+: (y ^ k).toWord := by
    rw [bl1902 y zxJ k,zLS]
    exact hpre.trans (bl756 _ (le_max_right _ _))
  have hlen:b.toWord.length + y.toWord.length - Nat.gcd b.toWord.length y.toWord.length ≤
      (List.replicate q b.toWord).flatten.length := by
    simp only [List.length_flatten,List.map_replicate,List.sum_replicate,
      nsmul_eq_mul,Nat.cast_id,zA5]
    have hq:q = b.toWord.length + v.toWord.length := rfl
    omega
  have zxC := bl144 b y zad zxJ k
    (by dsimp only [k]; omega) _ ZIb ZIc hlen
  have hrot:v.toWord.rotate P.length = Q ++ P := by rw [hv,List.rotate_append_length_eq]
  have hvy:IsConj v y := by
    simpa only [hrot,FreeGroup.mk_toWord] using bl956 v.toWord P.length
  exact bl1138 H n b y c hc hcn s hs
    (hvy.symm.trans Tk) zxC
theorem bl1036 {m:ℕ}
    (H:Subgroup (FreeGroup (Fin m))) [H.Normal] (n:ℕ)
    (b c:FreeGroup (Fin m)) (zad:FreeGroup.IsCyclicallyReduced b.toWord)
    (zt8:FreeGroup.IsCyclicallyReduced c.toWord) (hc:IsPrimitive c)
    (hcn:c ^ n ∈ H) (hbn:b ^ n ∉ H)
    (jI:¬(List.replicate 45 c.toWord).flatten <:+: (List.replicate 3 b.toWord).flatten)
    (N:ℕ):¬(List.replicate 166 c.toWord).flatten <:+: (List.replicate N b.toWord).flatten := by
  have ziH:∀ P Q:List (Fin m × Bool),b.toWord = P ++ Q →
      ¬(List.replicate 165 c.toWord).flatten <:+: Q ++ P := by
    intro P Q hcut hsub
    have ZiQ:Q ++ P <:+: (List.replicate 3 b.toWord).flatten := by
      refine ⟨P,Q ++ b.toWord,?_⟩
      simp only [hcut,List.replicate_succ,List.replicate_zero,List.flatten_cons,
        List.flatten_nil,List.append_nil,List.append_assoc]
    exact jI (((bl756 c.toWord (show 45 ≤ 165 by omega)).isInfix.trans hsub).trans ZiQ)
  intro Vm
  obtain ⟨s,Tk⟩ := bl836 b c zad zt8 hc ziH N Vm
  apply hbn
  apply bl1140 H b (c ^ s) n
    ((QuotientGroup.mk' H).map_isConj Tk)
  have heq:(c ^ s) ^ n = (c ^ n) ^ s := by
    rw [← pow_mul,← pow_mul,Nat.mul_comm s n]
  rw [heq]
  exact H.pow_mem hcn s
theorem bl1201 {G:Type*} [Group G] {N M:Subgroup G}
    [N.Normal] [M.Normal] (hNM:N ≤ M) (x y:G)
    (hxy:IsConj (QuotientGroup.mk' N x) (QuotientGroup.mk' N y)) :
    IsConj (QuotientGroup.mk' M x) (QuotientGroup.mk' M y) := by
  exact (QuotientGroup.map N M (MonoidHom.id G) hNM).map_isConj hxy
end ART
namespace ART
theorem bl1104 (m n:ℕ)
    {zC:ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hm:2 ≤ m) (hn:Odd n) (zF:557 ≤ n) (r:ℕ)
    (qO:Ar38 m n r zC)
    (A b:FreeGroup (Fin m)) (hb:b ≠ 1)
    (hcyc:FreeGroup.IsCyclicallyReduced b.toWord)
    (hnon:A ^ n ∉ Subgroup.normalClosure (⋃ i ≤ r + 1,rankRels n i))
    (v7:∃ K M₀:ℕ,∃ W Z:FreeGroup (Fin m),
      ∀ M,M₀ ≤ M → (Ar108 n r (A ^ M)).toWord =
        W.toWord ++ (List.replicate (M - K) b.toWord).flatten ++ Z.toWord)
    (q7:∀ s:ℕ,∀ c:FreeGroup (Fin m),IsPrimitive c →
      c ^ n ∈ rankRels n (r + 1) → ¬(List.replicate 45 c.toWord).flatten <:+:
        FreeGroup.reduceCyclically (Ar108 n r (A ^ (2 ^ s))).toWord) :
    ∀ c:FreeGroup (Fin m),IsPrimitive c → c ^ n ∈ rankRels n (r + 1) →
      ∀ N,¬(List.replicate 166 c.toWord).flatten <:+: (List.replicate N b.toWord).flatten := by
  have Tk := bl1544 m n hm hn zF r qO A b v7
  have zPM := bl1201 (bl1245 (Nat.le_succ r)) A b Tk
  have zRc:b ^ n ∉ Subgroup.normalClosure (⋃ i ≤ r + 1,rankRels n i) :=
    fun hbn => hnon (bl1140 _ A b n zPM hbn)
  obtain ⟨K,M₀,W,Z,v7⟩ := v7
  let D := 2 * (max W.toWord.length Z.toWord.length + b.toWord.length) + 4 * b.toWord.length
  let s := M₀ + K + D
  have hs:s < (2:ℕ) ^ s := Nat.lt_two_pow_self
  have ZId:M₀ + K + D < 2 ^ s := hs
  have hM₀:M₀ ≤ 2 ^ s := by omega
  have hD:D ≤ 2 ^ s - K := by omega
  have zqg:0 < b.toWord.length := List.length_pos_iff.mpr
    (fun h => hb (FreeGroup.toWord_eq_nil_iff.mp h))
  have hmul:2 ^ s - K ≤ (2 ^ s - K) * b.toWord.length := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (2 ^ s - K) (show 1 ≤ b.toWord.length by omega)
  have zLc := bl1792 b hb W.toWord Z.toWord
    (2 ^ s - K) (hD.trans hmul)
  rw [← v7 (2 ^ s) hM₀] at zLc
  intro c hc hrel N Vm
  have jI:¬(List.replicate 45 c.toWord).flatten <:+: (List.replicate 3 b.toWord).flatten :=
    fun h => q7 s c hc hrel (h.trans zLc)
  have htwo:c.toWord ++ c.toWord <+: (List.replicate 166 c.toWord).flatten := by
    have heq:(List.replicate 2 c.toWord).flatten = c.toWord ++ c.toWord := by
      simp only [List.replicate_succ,List.replicate_zero,List.flatten_cons,
        List.flatten_nil,List.append_nil]
    rw [← heq]
    exact bl756 c.toWord (show 2 ≤ 166 by omega)
  have zt8 := bl190 _ _ (hcyc.flatten_replicate N).isReduced
    (htwo.isInfix.trans Vm)
  have hcn:c ^ n ∈ Subgroup.normalClosure (⋃ i ≤ r + 1,rankRels n i) :=
    Subgroup.subset_normalClosure (Set.mem_iUnion.mpr
      ⟨r + 1,Set.mem_iUnion.mpr ⟨le_rfl,hrel⟩⟩)
  exact bl1036 _ n b c hcyc zt8 hc hcn zRc jI N Vm
theorem bl1103 (m n:ℕ)
    {zC:ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hm:2 ≤ m) (hn:Odd n) (zF:557 ≤ n) (r:ℕ)
    (qO:∀ j,j ≤ r + 1 → Ar38 m n j zC)
    (A:FreeGroup (Fin m)) (hA:A ∈ canonicalWords n r)
    (jI:∀ c:FreeGroup (Fin m),IsPrimitive c → c ^ n ∈ rankRels n (r + 1) →
      ¬(List.replicate 45 c.toWord).flatten <:+: FreeGroup.reduceCyclically A.toWord)
    (hnon:A ^ n ∉ Subgroup.normalClosure (⋃ i ≤ r + 1,rankRels n i))
    (b:FreeGroup (Fin m)) (hb:b ≠ 1) (hcyc:FreeGroup.IsCyclicallyReduced b.toWord)
    (v7:∃ K M₀:ℕ,∃ W Z:FreeGroup (Fin m),
      ∀ M,M₀ ≤ M → (Ar108 n r (A ^ M)).toWord =
        W.toWord ++ (List.replicate (M - K) b.toWord).flatten ++ Z.toWord) :
    ∀ c:FreeGroup (Fin m),IsPrimitive c → c ^ n ∈ rankRels n (r + 1) →
      ∀ N,¬(List.replicate 166 c.toWord).flatten <:+: (List.replicate N b.toWord).flatten := by
  classical
  by_cases q7:∀ s:ℕ,∀ c:FreeGroup (Fin m),IsPrimitive c →
      c ^ n ∈ rankRels n (r + 1) → ¬(List.replicate 45 c.toWord).flatten <:+:
        FreeGroup.reduceCyclically (Ar108 n r (A ^ (2 ^ s))).toWord
  · exact bl1104 m n hm hn zF r
      (qO r (Nat.le_succ r)) A b hb hcyc hnon v7 q7
  · have hex:∃ t:ℕ,∃ c:FreeGroup (Fin m),IsPrimitive c ∧
        c ^ n ∈ rankRels n (r + 1) ∧ (List.replicate 45 c.toWord).flatten <:+:
          FreeGroup.reduceCyclically (Ar108 n r (A ^ (2 ^ t))).toWord := by
      simpa only [not_forall,_root_.not_imp,not_not,exists_prop] using q7
    let t := Nat.find hex
    obtain ⟨c,hc,hrel,hbad⟩ := Nat.find_spec hex
    have ZjM:0 < t := by
      by_contra ht
      have ZpB:Nat.find hex = 0 := by change t = 0; omega
      rw [ZpB,pow_zero,pow_one,(qO r (Nat.le_succ r)).fixed A hA] at hbad
      exact jI c hc hrel hbad
    have zP:∀ d:FreeGroup (Fin m),IsPrimitive d → d ^ n ∈ rankRels n (r + 1) →
        ¬(List.replicate 45 d.toWord).flatten <:+:
          FreeGroup.reduceCyclically (Ar108 n r (A ^ (2 ^ (t - 1)))).toWord := by
      intro d hd zA6 zBW
      exact Nat.find_min hex (show t - 1 < Nat.find hex by change t - 1 < t; omega)
        ⟨d,hd,zA6,zBW⟩
    let Aprev := Ar108 n r (A ^ (2 ^ (t - 1)))
    have ZiR:Aprev ∈ canonicalWords n r := bl1219 (qO r (Nat.le_succ r)) _
    have VZ:Ar108 n r (Aprev * Aprev) = Ar108 n r (A ^ (2 ^ t)) := by
      dsimp only [Aprev]
      rw [bl1222 (qO r (Nat.le_succ r)),
        bl1223 (qO r (Nat.le_succ r)),← pow_add]
      have hexp:2 ^ (t - 1) + 2 ^ (t - 1) = 2 ^ t := by
        calc
          _ = 2 ^ (t - 1) * 2 := (Nat.mul_two _).symm
          _ = 2 ^ (t - 1 + 1) := (pow_succ 2 (t - 1)).symm
          _ = _ := by rw [Nat.sub_add_cancel ZjM]
      rw [hexp]
    have z6a:(List.replicate 15 c.toWord).flatten <:+:
        FreeGroup.reduceCyclically Aprev.toWord := by
      by_contra hno
      have zF := bl172
        (fun j hj => qO j (hj.trans (Nat.le_succ r))) Aprev ZiR c hc
        ((qO (r + 1) le_rfl).rel_not_mem_earlier _ hrel) hno
      rw [VZ] at zF
      exact zF hbad
    have hnot:c ^ n ∉ (⋃ i ≤ r,rankRels n i) :=
      (qO (r + 1) le_rfl).rel_not_mem_earlier _ hrel
    have hreal₀ := ((qO r (Nat.le_succ r)).triangle Aprev ZiR Aprev ZiR).1
    generalize htuple₀:zC r Aprev Aprev = tuple₀ at hreal₀
    obtain ⟨p₀,q₀,X₀,e₁,e₂,e₃⟩ := tuple₀
    obtain ⟨htri₀,_,_,_,hcan₀⟩ :=
      (bl1877 n r Aprev Aprev p₀ q₀ X₀ e₁ e₂ e₃).mp hreal₀
    obtain ⟨hleft₀,hright₀⟩ := hreal₀.square_body_decompositions
    let P₀ := FreeGroup.reduceCyclically.conjugator Aprev.toWord
    obtain ⟨U,V,hp₀,hq₀,hU,hV⟩ := bl1847
      (List.replicate 15 c.toWord).flatten P₀ (FreeGroup.reduceCyclically Aprev.toWord)
      (FreeGroup.invRev P₀) p₀.toWord q₀.toWord e₁.toWord e₂.toWord hleft₀ hright₀
      ((bl854 n r 15 e₁).mp htri₀.free.1 c hc hnot)
      ((bl854 n r 15 e₂).mp htri₀.free.2.1 c hc hnot) z6a
    let At := Ar108 n r (A ^ (2 ^ t))
    have hAt:At ∈ canonicalWords n r := bl1219 (qO r (Nat.le_succ r)) _
    have Zw8:At.toWord = P₀ ++ (U ++ e₃.toWord ++ V) ++ FreeGroup.invRev P₀ := by
      rw [hp₀,hq₀,VZ] at hcan₀
      simpa only [List.append_assoc] using hcan₀
    have Zw9:FreeGroup.reduceCyclically At.toWord <:+: U ++ e₃.toWord ++ V := by
      rw [Zw8,bl1769]
      exact bl170 _
    have hreal₁ := ((qO r (Nat.le_succ r)).triangle At hAt At hAt).1
    generalize htuple₁:zC r At At = tuple₁ at hreal₁
    obtain ⟨p₁,q₁,X₁,d₁,d₂,d₃⟩ := tuple₁
    have htri₁ := ((bl1877 n r At At p₁ q₁ X₁ d₁ d₂ d₃).mp hreal₁).1
    obtain ⟨M,ZiS,hM,zAh⟩ :=
      Ar85.canonical_powers_of_marked_core (qO r (Nat.le_succ r))
        hAt hreal₁ c hc hnot hbad
    have Zxa:M <:+: U ++ e₃.toWord ++ V :=
      (show M <:+: FreeGroup.reduceCyclically At.toWord from ⟨d₂.toWord,d₁.toWord,ZiS.symm⟩).trans Zw9
    obtain ⟨U₁,E₁,V₁,zDI,hU₁,hE₁,hV₁⟩ :=
      bl304 M U e₃.toWord V Zxa
    let E := FreeGroup.reduceCyclically.conjugator At.toWord ++ d₂.toWord ++ M
    let F := d₁.toWord ++ FreeGroup.invRev (FreeGroup.reduceCyclically.conjugator At.toWord)
    let v:FreeGroup (Fin m) := FreeGroup.mk (d₃.toWord ++ M)
    have hpowers' (N:ℕ):(Ar108 n r (At ^ (N + 1))).toWord =
        E ++ (List.replicate N (d₃.toWord ++ M)).flatten ++ F := by
      simpa only [E,F,List.append_assoc] using zAh N
    have Zo0:(d₃.toWord ++ M) ++ (d₃.toWord ++ M) <:+:
        (Ar108 n r (At ^ (2 + 1))).toWord := by
      refine ⟨E,F,?_⟩
      simpa only [List.replicate_succ,List.replicate_zero,List.flatten_cons,
        List.flatten_nil,List.append_nil] using (hpowers' 2).symm
    have z8z := bl190 _ _ FreeGroup.isReduced_toWord Zo0
    have JG:v.toWord = d₃.toWord ++ M := by rw [FreeGroup.toWord_mk,z8z.isReduced.reduce_eq]
    have ZiP:FreeGroup.IsCyclicallyReduced v.toWord := by rw [JG]; exact z8z
    have z1y:0 < c.toWord.length := List.length_pos_iff.mpr
      (fun h => hc.ne_one (FreeGroup.toWord_eq_nil_iff.mp h))
    have zPO := hM.length_le
    simp only [List.length_flatten,List.map_replicate,List.sum_replicate,
      nsmul_eq_mul,Nat.cast_id] at zPO
    have Zw5:v ≠ 1 := by
      intro hv
      have hlen := congrArg List.length JG
      rw [hv,FreeGroup.toWord_one,List.length_nil,List.length_append] at hlen
      omega
    have Tk := bl1544 m n hm hn zF r
      (qO r (Nat.le_succ r)) A b v7
    have zPM := bl1201 (bl1245 (Nat.le_succ r)) A b Tk
    have zRc:b ^ n ∉ Subgroup.normalClosure (⋃ i ≤ r + 1,rankRels n i) :=
      fun hbn => hnon (bl1140 _ A b n zPM hbn)
    have Zxb (N:ℕ):Ar108 n r (At ^ (N + 1)) =
        Ar108 n r (A ^ (2 ^ t * (N + 1))) := by
      apply ((qO r (Nat.le_succ r)).classify _ _).mpr
      rw [pow_mul,map_pow,map_pow]
      exact congrArg (fun x => x ^ (N + 1))
        (bl1231 (qO r (Nat.le_succ r)) (A ^ (2 ^ t)))
    obtain ⟨K,M₀,W,Z,v7⟩ := v7
    have zW0:∀ B:ℕ,∃ K' N:ℕ,B ≤ K' ∧
        W.toWord ++ (List.replicate K' b.toWord).flatten ++ Z.toWord =
          E ++ (List.replicate N v.toWord).flatten ++ F := by
      intro B
      let N := M₀ + K + B
      let J := 2 ^ t * (N + 1)
      have hN:N = M₀ + K + B := rfl
      have hpos:1 ≤ (2:ℕ) ^ t := Nat.pow_pos (by omega)
      have hJ:N + 1 ≤ J := by
        simpa only [Nat.one_mul] using Nat.mul_le_mul_right (N + 1) hpos
      have hJ₀:M₀ ≤ J := by omega
      have hB:B ≤ J - K := by omega
      refine ⟨J - K,N,hB,?_⟩
      calc
        _ = (Ar108 n r (A ^ J)).toWord := (v7 J hJ₀).symm
        _ = (Ar108 n r (At ^ (N + 1))).toWord := congrArg FreeGroup.toWord (Zxb N).symm
        _ = _ := by rw [hpowers',JG]
    have zks := bl420 b.toWord v.toWord
      W.toWord Z.toWord E F (fun h => hb (FreeGroup.toWord_eq_nil_iff.mp h)) zW0
    intro d hd zA6 N Vm
    obtain ⟨J,hJ⟩ := zks N
    have ZiT:(List.replicate 166 d.toWord).flatten <:+: (List.replicate J v.toWord).flatten := Vm.trans hJ
    have hd₂:d.toWord ++ d.toWord <+: (List.replicate 166 d.toWord).flatten := by
      have heq:(List.replicate 2 d.toWord).flatten = d.toWord ++ d.toWord := by
        simp only [List.replicate_succ,List.replicate_zero,List.flatten_cons,
          List.flatten_nil,List.append_nil]
      rw [← heq]
      exact bl756 _ (show 2 ≤ 166 by omega)
    have zA9 := bl190 _ _ (ZiP.flatten_replicate J).isReduced
      (hd₂.isInfix.trans ZiT)
    have hd₃free := htri₁.free.2.2.not_next_rank_power_of_core (qO (r + 1) le_rfl) d hd zA6
    have he₃free := htri₀.free.2.2.not_next_rank_power_of_core (qO (r + 1) le_rfl) d hd zA6
    have ZCV:¬(List.replicate 45 d.toWord).flatten <:+: U₁ :=
      fun h => zP d hd zA6 (h.trans (hU₁.trans hU.isInfix))
    have ZCW:¬(List.replicate 45 d.toWord).flatten <:+: V₁ :=
      fun h => zP d hd zA6 (h.trans (hV₁.trans hV.isInfix))
    have zui:¬(List.replicate 15 d.toWord).flatten <:+: E₁ := fun h => he₃free (h.trans hE₁)
    have Zxc:v.toWord = d₃.toWord ++ U₁ ++ E₁ ++ V₁ := by
      rw [JG,zDI]; simp only [List.append_assoc]
    obtain ⟨s,hvs⟩ := bl835 v d ZiP zA9 hd
      d₃.toWord U₁ E₁ V₁ Zxc hd₃free ZCV zui ZCW J ZiT
    have hs:s ≠ 0 := by
      intro hs
      rw [hs,pow_zero] at hvs
      exact Zw5 (isConj_one_left.mp hvs)
    have hdn:d ^ n ∈ Subgroup.normalClosure (⋃ i ≤ r + 1,rankRels n i) :=
      Subgroup.subset_normalClosure (Set.mem_iUnion.mpr
        ⟨r + 1,Set.mem_iUnion.mpr ⟨le_rfl,zA6⟩⟩)
    exact zRc (bl1139 _ n b v d hb hcyc ZiP hd hdn s hs hvs zks)
end ART
namespace ART
theorem bl119 (m n:ℕ)
    {zC:ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)} (hm:2 ≤ m) (hn:Odd n)
    (zF:557 ≤ n) (r:ℕ) (qO:∀ j,j ≤ r + 1 → Ar38 m n j zC) (a:FreeGroup (Fin m)) (ha:IsPrimitive a)
    (hcyc:FreeGroup.IsCyclicallyReduced a.toWord)
    (hnot:a ^ n ∉ (⋃ i ≤ r,rankRels n i))
    (hocc:∃ A ∈ canonicalWords n r,
      (List.replicate 15 a.toWord).flatten <:+: A.toWord)
    (jI:∀ b:FreeGroup (Fin m),IsPrimitive b → b ^ n ∈ rankRels n (r + 1) →
      ∀ N,¬(List.replicate 166 b.toWord).flatten <:+: (List.replicate N a.toWord).flatten) :
    ∀ M,60 ≤ M → ¬Ar5 n (r + 1) 199 (Ar108 n r (a ^ M)) := by
  obtain ⟨Y,X,_,_,⟨D,vL,hD,hvL,hY⟩,⟨E,vR,hE,hvR,hX⟩,v7⟩ :=
    bl124 m n hm hn zF r (fun j hj => qO j (hj.trans (Nat.le_succ r))) a ha hcyc hnot hocc
  intro M hM qG
  obtain ⟨b,hb,_,hrel,k,u,ZA,ZH,hlen⟩ :=
    (bl786 n (r + 1) 199 (Ar108 n r (a ^ M))).mp qG
  let middle := vL ++ (List.replicate (M - 30) a.toWord).flatten ++ vR
  have Kh:(Ar108 n r (a ^ M)).toWord = D.toWord ++ middle ++ E.toWord := by
    rw [v7 M hM,hY,hX]
    simp only [middle,List.append_assoc]
  have hmid:middle <:+: (List.replicate M a.toWord).flatten := by
    obtain ⟨L₀,hL₀⟩ := hvL
    obtain ⟨R₀,hR₀⟩ := hvR
    refine ⟨L₀,R₀,?_⟩
    calc
      L₀ ++ middle ++ R₀ = (L₀ ++ vL) ++
          (List.replicate (M - 30) a.toWord).flatten ++ (vR ++ R₀) := by
        simp only [middle,List.append_assoc]
      _ = (List.replicate 15 a.toWord).flatten ++
          (List.replicate (M - 30) a.toWord).flatten ++
            (List.replicate 15 a.toWord).flatten := by rw [hL₀,hR₀]
      _ = (List.replicate (15 + (M - 30) + 15) a.toWord).flatten := by
        rw [← List.flatten_append,← List.replicate_add,
          ← List.flatten_append,← List.replicate_add]
      _ = _ := by rw [show 15 + (M - 30) + 15 = M by omega]
  have hnoD := Ar12.not_next_rank_power_of_core (qO (r + 1) le_rfl) hD b hb hrel
  have hnoE := Ar12.not_next_rank_power_of_core (qO (r + 1) le_rfl) hE b hb hrel
  have ZCX:¬(List.replicate 166 b.toWord).flatten <:+: middle :=
    fun h => jI b hb hrel M (h.trans hmid)
  rw [Kh] at ZH
  have ZV := bl1106 b.toWord D.toWord middle E.toWord
    15 166 15 k hnoD ZCX hnoE u ZH ZA
  have ZiU:u.length < 199 * b.toWord.length := ZV
  have Zxd:(u.length:ℚ) < (199:ℚ) * (b.toWord.length:ℚ) := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using
      (show (u.length:ℚ) < ((199 * b.toWord.length:ℕ):ℚ) from Nat.cast_lt.mpr ZiU)
  exact (lt_asymm hlen Zxd)
theorem bl117 (m n:ℕ)
    {zC:ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)} (hm:2 ≤ m) (hn:Odd n)
    (zF:557 ≤ n) (r:ℕ) (qO:∀ j,j ≤ r + 1 → Ar38 m n j zC) (a:FreeGroup (Fin m)) (ha:IsPrimitive a)
    (hcyc:FreeGroup.IsCyclicallyReduced a.toWord)
    (hnot:a ^ n ∉ (⋃ i ≤ r,rankRels n i))
    (hocc:∃ A ∈ canonicalWords n r,
      (List.replicate 15 a.toWord).flatten <:+: A.toWord)
    (jI:∀ b:FreeGroup (Fin m),IsPrimitive b → b ^ n ∈ rankRels n (r + 1) →
      ∀ N,¬(List.replicate 166 b.toWord).flatten <:+: (List.replicate N a.toWord).flatten) :
    ∀ M,60 ≤ M → Ar108 n (r + 1) (a ^ M) = Ar108 n r (a ^ M) := by
  intro M hM
  have ZV := bl119 m n hm hn zF r qO a ha hcyc hnot hocc jI M hM
  have hmem:Ar108 n r (a ^ M) ∈ canonicalWords n (r + 1) := by
    apply (qO (r + 1) le_rfl).immediate (Nat.zero_lt_succ r)
    · simpa only [Nat.add_sub_cancel] using
        bl1219 ((qO r (Nat.le_succ r))) (a ^ M)
    · intro qG
      exact ZV (qG.mono_threshold (bl974 n zF))
  rw [← bl1213 (qO r (Nat.le_succ r))
    (qO (r + 1) le_rfl) (Nat.le_succ r) (a ^ M)]
  exact (qO (r + 1) le_rfl).fixed _ hmem
end ART
section
open ART
variable (advance:∀ (m n:ℕ)
    (hm:2 ≤ m) (hn:Odd n) (zF:557 ≤ n) (r:ℕ) (hr:1 ≤ r)
    (zC:ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (zP:∀ i,i ≤ r → Ar37 m n i zC),
    ∃ next,(∀ i,i ≤ r → next i = zC i) ∧
      ∀ i,i ≤ r + 1 → Ar37 m n i next)
include advance
namespace ART
theorem bl443 (m n:ℕ) :
    ∃ zC,Ar37 m n 0 zC := by
  obtain ⟨zC,Vh⟩ := bl446 m n
  refine ⟨zC,{ toRankHypotheses := Vh,pf_rankOne_sides := ?_ }⟩
  intro hr
  omega
theorem bl442 (m n:ℕ) (hm:2 ≤ m) (hn:Odd n)
    (zF:557 ≤ n) (r:ℕ)
    (zC:ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (zP:∀ i,i ≤ r → Ar37 m n i zC) :
    ∃ next,(∀ i,i ≤ r → next i = zC i) ∧
      ∀ i,i ≤ r + 1 → Ar37 m n i next := by
  by_cases hr:r = 0
  · subst r
    obtain ⟨next,zGG,VZ,v7⟩ := bl445
      m n hm hn zF zC (zP 0 le_rfl).toRankHypotheses
    refine ⟨next,?_,?_⟩
    · intro i hi
      have hi0:i = 0 := by omega
      subst i
      exact zGG
    · intro i hi
      refine {
        toRankHypotheses := VZ i hi
        pf_rankOne_sides := ?_ }
      intro _
      exact v7
  · exact advance m n hm hn zF r (by omega) zC zP
theorem bl444 (m n:ℕ) (hm:2 ≤ m) (hn:Odd n) (zF:557 ≤ n) :
    ∃ zC,∀ r,RankHypotheses m n r zC := by
  obtain ⟨zC,h⟩ := bl427 (Ar37 m n)
    (fun _ _ _ hfg h => h.congr_upto hfg) (bl443 advance m n)
    (fun r f hf => bl442 advance m n hm hn zF r f hf)
  exact ⟨zC,fun r => (h r).toRankHypotheses⟩
end ART
namespace ART
theorem rankHypotheses (m n:ℕ) (hm:2 ≤ m) (hn:Odd n) (zF:557 ≤ n) :
    ∀ r,RankHypotheses m n r (Ar114 n) :=
  bl1814 m n (bl444 advance m n hm hn zF)
theorem bl1237 (m n:ℕ) (hm:2 ≤ m) (hn:Odd n) (zF:557 ≤ n) :
    ∀ r,Ar38 m n r (Ar114 n) :=
  fun r => (rankHypotheses advance m n hm hn zF r).toAr38
theorem bl1777 (m n:ℕ) (hm:2 ≤ m) (hn:Odd n) (zF:557 ≤ n)
    (x:FreeGroup (Fin m)) {i j:ℕ} (hi:x ∈ rankRels n i)
    (hj:x ∈ rankRels n j):i = j := by
  rcases lt_trichotomy i j with hij | hij | hij
  · exact False.elim (Set.disjoint_left.mp
      ((bl1237 advance m n hm hn zF j).rel_disjoint i hij) hi hj)
  · exact hij
  · exact False.elim (Set.disjoint_left.mp
      ((bl1237 advance m n hm hn zF i).rel_disjoint j hij) hj hi)
theorem Ar5.exists_short_period {m n r:ℕ} {q:ℚ} (hq:1 ≤ q)
    {x:FreeGroup (Fin m)} (hx:Ar5 n r q x) :
    ∃ a:FreeGroup (Fin m),a.toWord.length ≤ x.toWord.length ∧ a ^ n ∈ rankRels n r := by
  obtain ⟨a,_,_,hrel,k,u,_,ZH,hlen⟩ := (bl786 n r q x).mp hx
  have qZ:(a.toWord.length:ℚ) ≤ q * (a.toWord.length:ℚ) := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg a.toWord.length)
  have q5:a.toWord.length < u.length := Nat.cast_lt.mp (qZ.trans_lt hlen)
  exact ⟨a,q5.le.trans ZH.length_le,hrel⟩
theorem bl302 (m n:ℕ) (hm:2 ≤ m) (hn:Odd n)
    (zF:557 ≤ n) (x:FreeGroup (Fin m)) (q:ℚ) (hq:1 ≤ q) :
    ∃ R,∀ r,R ≤ r → ¬Ar5 n r q x := by
  let s:Set (FreeGroup (Fin m)) :=
    {a | a.toWord.length ≤ x.toWord.length ∧ ∃ r,a ^ n ∈ rankRels n r}
  have hs:s.Finite := (bl745 x.toWord.length).subset
    (fun _ ha => ha.1)
  obtain ⟨R,hR⟩ := bl722 hs
    (fun a r => a ^ n ∈ rankRels n r) (fun _ ha => ha.2)
  refine ⟨R,?_⟩
  intro r hr qG
  obtain ⟨a,ha,har⟩ := qG.exists_short_period advance hq
  obtain ⟨i,hi,hai⟩ := hR a ⟨ha,r,har⟩
  have hir := bl1777 advance m n hm hn zF (a ^ n) hai har
  omega
theorem bl91 (m n:ℕ) (hm:2 ≤ m) (hn:Odd n)
    (zF:557 ≤ n) (x:FreeGroup (Fin m))
    (hfix:∀ r,Ar108 n r x = x):canonicalForm n x = x := by
  rw [bl90 m n hm hn zF x 0
    (fun i _ => (hfix i).trans (hfix 0).symm),hfix 0]
end ART
namespace ART
theorem bl1232 (m n:ℕ) (hm:2 ≤ m) (hn:Odd n)
    (zF:557 ≤ n) (x:FreeGroup (Fin m)) :
    ∃ s,∀ i,s ≤ i → Ar108 n i x = Ar108 n s x := by
  have h := bl1237 advance m n hm hn zF
  have hcf (z:FreeGroup (Fin m)) (hz:IsCubeFree z.toWord) :
      ∃ s,∀ i,s ≤ i → Ar108 n i z = Ar108 n s z := by
    have hmem := hz.mem_canonicalWords h zF
    refine ⟨0,?_⟩
    intro i hi
    rw [(h i).fixed z (hmem i),(h 0).fixed z (hmem 0)]
  refine FreeGroup.induction_on x ?_ ?_ ?_ ?_
  · apply hcf 1
    simpa only [FreeGroup.toWord_one] using (IsCubeFree.nil (α := Fin m × Bool))
  · intro a
    apply hcf (FreeGroup.of a)
    simpa only [FreeGroup.toWord_of] using IsCubeFree.singleton (a,true)
  · intro a ih
    obtain ⟨s,hs⟩ := ih
    refine ⟨s,?_⟩
    intro i hi
    rw [(h i).inv,(h s).inv,hs i hi]
  · intro x y hx hy
    exact bl1224 h x y hx hy
theorem bl89 (m n:ℕ) (hm:2 ≤ m) (hn:Odd n)
    (zF:557 ≤ n) (x y:FreeGroup (Fin m)) (r:ℕ)
    (hxy:Ar108 n r x = Ar108 n r y) :
    canonicalForm n x = canonicalForm n y := by
  obtain ⟨sx,hsx⟩ := bl1232 advance m n hm hn zF x
  obtain ⟨sy,hsy⟩ := bl1232 advance m n hm hn zF y
  let R := max r (max sx sy)
  have hr:r ≤ R := le_max_left _ _
  have hx:sx ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have hy:sy ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  have hsxR:∀ i,R ≤ i → Ar108 n i x = Ar108 n R x :=
    fun i hi => (hsx i (hx.trans hi)).trans (hsx R hx).symm
  have hsyR:∀ i,R ≤ i → Ar108 n i y = Ar108 n R y :=
    fun i hi => (hsy i (hy.trans hi)).trans (hsy R hy).symm
  rw [bl90 m n hm hn zF x R hsxR,
    bl90 m n hm hn zF y R hsyR,
    ← bl1214 (bl1237 advance m n hm hn zF) hr x,
    ← bl1214 (bl1237 advance m n hm hn zF) hr y,hxy]
theorem bl88 (m n:ℕ) (hm:2 ≤ m) (hn:Odd n)
    (zF:557 ≤ n) (x y:FreeGroup (Fin m)) :
    canonicalForm n x = canonicalForm n y ↔
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ r,rankRels n r)) x =
        QuotientGroup.mk' (Subgroup.normalClosure (⋃ r,rankRels n r)) y := by
  constructor
  · intro hxy
    obtain ⟨sx,hsx⟩ := bl1232 advance m n hm hn zF x
    obtain ⟨sy,hsy⟩ := bl1232 advance m n hm hn zF y
    rw [bl90 m n hm hn zF x sx hsx,
      bl90 m n hm hn zF y sy hsy] at hxy
    have hqx := bl1231
      (bl1237 advance m n hm hn zF sx) x
    have hqy := bl1231
      (bl1237 advance m n hm hn zF sy) y
    have ZIe := (bl941 (rankRels n) _).mpr
      ⟨sx,QuotientGroup.eq_iff_div_mem.mp hqx⟩
    have ZIf := (bl941 (rankRels n) _).mpr
      ⟨sy,QuotientGroup.eq_iff_div_mem.mp hqy⟩
    have hxq := QuotientGroup.eq_iff_div_mem.mpr ZIe
    have hyq := QuotientGroup.eq_iff_div_mem.mpr ZIf
    rw [hxy] at hxq
    exact hxq.symm.trans hyq
  · intro hxy
    obtain ⟨r,hr⟩ := (bl941 (rankRels n) (x / y)).mp
      (QuotientGroup.eq_iff_div_mem.mp hxy)
    apply bl89 advance m n hm hn zF x y r
    exact ((bl1237 advance m n hm hn zF r).classify x y).mpr
      (QuotientGroup.eq_iff_div_mem.mpr hr)
theorem bl95 (m n:ℕ) (hm:2 ≤ m) (hn:Odd n)
    (zF:557 ≤ n) (x:FreeGroup (Fin m)) :
    ∀ i,canonicalForm n x ∈ canonicalWords n i := by
  obtain ⟨s,hs⟩ := bl1232 advance m n hm hn zF x
  rw [bl90 m n hm hn zF x s hs]
  exact bl1228 (bl1237 advance m n hm hn zF) x s hs
theorem bl97 (m n:ℕ) (hm:2 ≤ m) (hn:Odd n)
    (zF:557 ≤ n) (x:FreeGroup (Fin m)) :
    QuotientGroup.mk' (Subgroup.normalClosure (⋃ r,rankRels n r)) (canonicalForm n x) =
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ r,rankRels n r)) x := by
  obtain ⟨s,hs⟩ := bl1232 advance m n hm hn zF x
  rw [bl90 m n hm hn zF x s hs]
  apply QuotientGroup.eq_iff_div_mem.mpr
  apply (bl941 (rankRels n) _).mpr
  exact ⟨s,QuotientGroup.eq_iff_div_mem.mp
    (bl1231 (bl1237 advance m n hm hn zF s) x)⟩
end ART
namespace ART
theorem Ar10.pow (m n:ℕ) (hm:2 ≤ m) (hn:Odd n)
    (zF:557 ≤ n) (i:ℕ) (a:FreeGroup (Fin m))
    (ha:Ar10 n i a) (k:ℕ) (hk:0 < k) :
    Ar10 n i (a ^ k) :=
  Ar10.pow_of_core m n hm hn zF i
    (bl1237 advance m n hm hn zF i) a ha k hk
end ART
namespace ART
theorem bl1102 (m n:ℕ) (hm:2 ≤ m) (hn:Odd n)
    (zF:557 ≤ n) (r:ℕ) (A:FreeGroup (Fin m))
    (hA:A ∈ canonicalWords n r) (jI:¬Ar5 n (r + 1) 44 A)
    (hnon:A ^ n ∉ Subgroup.normalClosure (⋃ i,rankRels n i))
    (b:FreeGroup (Fin m)) (hb:b ≠ 1) (hcyc:FreeGroup.IsCyclicallyReduced b.toWord)
    (_hconj:IsConj (QuotientGroup.mk' (Subgroup.normalClosure (⋃ i,rankRels n i)) A)
      (QuotientGroup.mk' (Subgroup.normalClosure (⋃ i,rankRels n i)) b))
    (v7:∃ K M₀:ℕ,∃ W Z:FreeGroup (Fin m),
      ∀ M,M₀ ≤ M → (Ar108 n r (A ^ M)).toWord =
        W.toWord ++ (List.replicate (M - K) b.toWord).flatten ++ Z.toWord) :
    ∀ c:FreeGroup (Fin m),IsPrimitive c → c ^ n ∈ rankRels n (r + 1) →
      ∀ N,¬(List.replicate 166 c.toWord).flatten <:+: (List.replicate N b.toWord).flatten := by
  have zTJ:A ^ n ∉ Subgroup.normalClosure (⋃ i ≤ r + 1,rankRels n i) := by
    intro VZ
    exact hnon ((bl941 (rankRels n) _).mpr ⟨r + 1,VZ⟩)
  have ZiV:∀ c:FreeGroup (Fin m),IsPrimitive c → c ^ n ∈ rankRels n (r + 1) →
      ¬(List.replicate 45 c.toWord).flatten <:+: FreeGroup.reduceCyclically A.toWord := by
    intro c hc hrel hsub
    have ZCY := hsub.trans (bl170 A.toWord)
    have htwo:c.toWord ++ c.toWord <+: (List.replicate 45 c.toWord).flatten := by
      simpa only [List.replicate_succ,List.replicate_zero,List.flatten_cons,
        List.flatten_nil,List.append_nil] using
        (bl756 c.toWord (show 2 ≤ 45 by omega))
    have ZIg:FreeGroup.IsCyclicallyReduced c.toWord :=
      bl190 _ _ FreeGroup.isReduced_toWord (htwo.isInfix.trans ZCY)
    have hpos:(0:ℚ) < (c.toWord.length:ℚ) := Nat.cast_pos.mpr
      (List.length_pos_iff.mpr (fun hw => hc.ne_one (FreeGroup.toWord_eq_nil_iff.mp hw)))
    apply jI
    apply (bl786 n (r + 1) 44 A).mpr
    refine ⟨c,hc,ZIg,hrel,45,(List.replicate 45 c.toWord).flatten,
      List.infix_refl _,ZCY,?_⟩
    simpa only [List.length_flatten,List.map_replicate,List.sum_replicate,
      nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat] using
        mul_lt_mul_of_pos_right (by norm_num:(44:ℚ) < 45) hpos
  exact bl1103 m n hm hn zF r
    (fun j _ => bl1237 advance m n hm hn zF j) A hA ZiV zTJ b hb hcyc v7
theorem bl1101 (m n:ℕ) (hm:2 ≤ m) (hn:Odd n)
    (zF:557 ≤ n) (r:ℕ) (A:FreeGroup (Fin m))
    (hA:A ∈ canonicalWords n r) (jI:¬Ar5 n (r + 1) 44 A)
    (hnon:A ^ n ∉ Subgroup.normalClosure (⋃ i,rankRels n i))
    (b:FreeGroup (Fin m))
    (Tk:IsConj (QuotientGroup.mk' (Subgroup.normalClosure (⋃ i,rankRels n i)) A)
      (QuotientGroup.mk' (Subgroup.normalClosure (⋃ i,rankRels n i)) b))
    (v7:∃ K M₀:ℕ,∃ W Z:FreeGroup (Fin m),
      ∀ M,M₀ ≤ M → (Ar108 n r (A ^ M)).toWord =
        W.toWord ++ (List.replicate (M - K) b.toWord).flatten ++ Z.toWord) :
    ∃ K M₀:ℕ,∃ W Z:FreeGroup (Fin m),
      ∀ M,M₀ ≤ M → (Ar108 n (r + 1) (A ^ M)).toWord =
        W.toWord ++ (List.replicate (M - K) b.toWord).flatten ++ Z.toWord := by
  have zRc:b ^ n ∉ Subgroup.normalClosure (⋃ i,rankRels n i) :=
    fun hb => hnon (bl1140 _ A b n Tk hb)
  have hb:b ≠ 1 := by
    intro hb
    apply zRc
    rw [hb,one_pow]
    exact Subgroup.one_mem _
  have ZCZ:FreeGroup.IsCyclicallyReduced b.toWord := by
    obtain ⟨M,hM⟩ := bl419 A b v7 2
    apply bl190 _ _ FreeGroup.isReduced_toWord
    simpa only [List.replicate_succ,List.replicate_zero,List.flatten_cons,
      List.flatten_nil,List.append_nil] using hM
  have ZC0 := bl1102 advance m n hm hn zF r A hA jI hnon b hb ZCZ Tk v7
  obtain ⟨a,k,ha,hk,vF⟩ := bl431 b hb
  have Zo1:FreeGroup.IsCyclicallyReduced a.toWord :=
    bl189 a k hk (vF ▸ ZCZ)
  have Z4 (N:ℕ):(List.replicate N a.toWord).flatten <+:
      (List.replicate N b.toWord).flatten := by
    rw [vF,bl757 a Zo1 k N]
    apply bl756
    simpa only [one_mul] using Nat.mul_le_mul_right N (show 1 ≤ k by omega)
  have Zo2:a ^ n ∉ Subgroup.normalClosure (⋃ i,rankRels n i) := by
    intro haH
    apply zRc
    have hpow:b ^ n = (a ^ n) ^ k := by
      rw [vF,← pow_mul,← pow_mul,Nat.mul_comm k n]
    rw [hpow]
    exact Subgroup.pow_mem _ haH k
  have hnot (s:ℕ):a ^ n ∉ (⋃ i ≤ s,rankRels n i) := by
    intro zbZ
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp zbZ
    obtain ⟨_,hai⟩ := Set.mem_iUnion.mp hi
    exact Zo2 (Subgroup.subset_normalClosure (Set.mem_iUnion.mpr ⟨i,hai⟩))
  have hocc:∃ B ∈ canonicalWords n r,
      (List.replicate 15 a.toWord).flatten <:+: B.toWord := by
    obtain ⟨M,hM⟩ := bl419 A b v7 15
    exact ⟨Ar108 n r (A ^ M),
      bl1219 (bl1237 advance m n hm hn zF r) _,
      (Z4 15).isInfix.trans hM⟩
  have ZC1:∀ c:FreeGroup (Fin m),IsPrimitive c → c ^ n ∈ rankRels n (r + 1) →
      ∀ N,¬(List.replicate 166 c.toWord).flatten <:+: (List.replicate N a.toWord).flatten := by
    intro c hc hrel N hsub
    exact ZC0 c hc hrel N (hsub.trans (Z4 N).isInfix)
  have zoi := bl117 m n hm hn zF r
    (fun j _ => bl1237 advance m n hm hn zF j) a ha Zo1 (hnot r) hocc ZC1
  obtain ⟨Y,X,Zb7⟩ := bl121 m n hm hn zF r
    (fun j _ => bl1237 advance m n hm hn zF j) a ha Zo1 (hnot r) hocc
  have Zb8:∃ K M₀:ℕ,∃ W Z:FreeGroup (Fin m),
      ∀ M,M₀ ≤ M → (Ar108 n (r + 1) (a ^ M)).toWord =
        W.toWord ++ (List.replicate (M - K) a.toWord).flatten ++ Z.toWord := by
    refine ⟨30,60,Y,X,?_⟩
    intro M hM
    rw [zoi M hM]
    exact Zb7 M hM
  have zWX:∃ B ∈ canonicalWords n (r + 1),
      (List.replicate 15 a.toWord).flatten <:+: B.toWord := by
    obtain ⟨M,hM⟩ := bl419 a a Zb8 15
    exact ⟨Ar108 n (r + 1) (a ^ M),
      bl1219 (bl1237 advance m n hm hn zF (r + 1)) _,hM⟩
  obtain ⟨Kold,Mbase,L,R,ZiW⟩ := v7
  apply bl1131 m n hm hn zF (r + 1)
    (fun j _ => bl1237 advance m n hm hn zF j) a b A L R ha Zo1 k hk vF
    (hnot (r + 1)) zWX Kold Mbase
  intro M hM
  have zbb:Ar108 n r (A ^ M) = L * b ^ (M - Kold) * R := by
    simpa only [← FreeGroup.mul_mk,← FreeGroup.pow_mk,FreeGroup.mk_toWord] using
      congrArg FreeGroup.mk (ZiW M hM)
  have heq := (bl1231
    (bl1237 advance m n hm hn zF r) (A ^ M)).symm.trans
      (congrArg (QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r,rankRels n i))) zbb)
  exact QuotientGroup.eq_iff_div_mem.mpr
    (bl1245 (Nat.le_succ r) (QuotientGroup.eq_iff_div_mem.mp heq))
theorem bl411 (m n:ℕ) (hm:2 ≤ m) (hn:Odd n)
    (zF:557 ≤ n) (x:FreeGroup (Fin m))
    (hx:x ^ n ∉ Subgroup.normalClosure (⋃ r,rankRels n r)) :
    ∃ b:FreeGroup (Fin m),b ≠ 1 ∧ FreeGroup.IsCyclicallyReduced b.toWord ∧
      (∀ i,∃ A ∈ canonicalWords n i,
        (List.replicate 15 b.toWord).flatten <:+: A.toWord) ∧
      IsConj (QuotientGroup.mk' (Subgroup.normalClosure (⋃ r,rankRels n r)) x)
        (QuotientGroup.mk' (Subgroup.normalClosure (⋃ r,rankRels n r)) b) := by
  let A := canonicalForm n x
  have hA:∀ i,A ∈ canonicalWords n i :=
    bl95 advance m n hm hn zF x
  have GD:QuotientGroup.mk' (Subgroup.normalClosure (⋃ r,rankRels n r)) A =
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ r,rankRels n r)) x :=
    bl97 advance m n hm hn zF x
  have hnon:A ^ n ∉ Subgroup.normalClosure (⋃ i,rankRels n i) := by
    intro hAn
    apply hx
    apply (QuotientGroup.eq_one_iff _).mp
    change QuotientGroup.mk' (Subgroup.normalClosure (⋃ r,rankRels n r)) (x ^ n) = 1
    rw [map_pow,← GD,← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr hAn
  obtain ⟨R,hR⟩ := bl302 advance m n hm hn zF A 44 (by norm_num)
  have ZIh:A ^ n ∉ Subgroup.normalClosure (⋃ i ≤ R,rankRels n i) := by
    intro ZIi
    exact hnon ((bl941 (rankRels n) _).mpr ⟨R,ZIi⟩)
  obtain ⟨K,M₀,W,Z,b,v7,Zdd⟩ :=
    (rankHypotheses advance m n hm hn zF R).powers A ZIh
  have Tk:IsConj (QuotientGroup.mk' (Subgroup.normalClosure (⋃ i,rankRels n i)) A)
      (QuotientGroup.mk' (Subgroup.normalClosure (⋃ i,rankRels n i)) b) := by
    apply bl1201 (N := Subgroup.normalClosure (⋃ i ≤ R,rankRels n i))
      ?_ A b Zdd
    intro y hy
    exact (bl941 (rankRels n) y).mpr ⟨R,hy⟩
  have hall:∀ j,R ≤ j → ∃ K M₀:ℕ,∃ W Z:FreeGroup (Fin m),
      ∀ M,M₀ ≤ M → (Ar108 n j (A ^ M)).toWord =
        W.toWord ++ (List.replicate (M - K) b.toWord).flatten ++ Z.toWord := by
    intro j hj
    induction j,hj using Nat.le_induction with
    | base => exact ⟨K,M₀,W,Z,v7⟩
    | succ j hj ih =>
      exact bl1101 advance m n hm hn zF j A (hA j)
        (hR (j + 1) (hj.trans (Nat.le_succ j))) hnon b Tk ih
  have hb:b ≠ 1 := by
    intro hb
    apply hnon
    apply bl1140 _ A b n Tk
    rw [hb,one_pow]
    exact Subgroup.one_mem _
  have hcyc:FreeGroup.IsCyclicallyReduced b.toWord := by
    obtain ⟨M,hM⟩ := bl419 A b (hall R le_rfl) 2
    have zbN:b.toWord ++ b.toWord <:+:
        (Ar108 n R (A ^ M)).toWord := by
      simpa only [List.replicate_succ,List.replicate_zero,List.flatten_cons,
        List.flatten_nil,List.append_nil] using hM
    exact bl190 _ _ FreeGroup.isReduced_toWord zbN
  refine ⟨b,hb,hcyc,?_,?_⟩
  · intro i
    obtain ⟨M,hM⟩ := bl419 A b
      (hall (max i R) (le_max_right _ _)) 15
    refine ⟨Ar108 n (max i R) (A ^ M),?_,hM⟩
    exact bl100 (bl1237 advance m n hm hn zF) i (max i R)
      (le_max_left _ _) (bl1219 (bl1237 advance m n hm hn zF _) _)
  · rw [← GD]
    exact Tk
end ART
theorem buildRankTower:StepCover.Tower := by
  have ho:Odd 557 := ⟨278,rfl⟩
  have core := bl1237 advance 2 557 le_rfl ho le_rfl
  refine ⟨rankRels 557,canonicalWords 557,Ar108 557,?_,?_,?_,?_,
    bl114 2 557,?_⟩
  · intro a ha occ hn r hr sub
    apply bl1142 557 r hr a ha _ sub
    exact Ar10.pow advance 2 557 le_rfl ho le_rfl _ a
      (bl845 557 a ha hn occ _) 557 (by decide)
  · exact bl411 advance 2 557 le_rfl ho le_rfl
  · intro r x y h
    exact ((core r).classify x y).mpr (QuotientGroup.eq_iff_div_mem.mpr h)
  · exact fun r => (core r).fixed
  · intro i x hx q5
    apply (core (i + 1)).immediate (by omega) x (by simpa using hx)
    rintro ⟨a,ha,_,hr,k,u,hp,hu,hl⟩
    have hb := q5 a ha.ne_one hr k u hp hu
    have hb':(u.length:ℚ) ≤ 201 * (a.toWord.length:ℚ) := by exact_mod_cast hb
    exact hl.not_ge (hb'.trans (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)))
end
open ART
namespace StepNormalization
private def Normalization:Prop :=
  ∀ (m n:ℕ) (hm:2 ≤ m) (hn:Odd n)
    (zF:557 ≤ n) (r:ℕ) (hr:1 ≤ r)
    (zC:ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (zP:∀ i,i ≤ r → Ar37 m n i zC),
    Ar49 m n (r + 1)
private def Geometry:Prop :=
  ∀ (m n:ℕ) (hm:2 ≤ m) (hn:Odd n)
    (zF:557 ≤ n) (r:ℕ) (hr:1 ≤ r)
    (zC:ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (zP:∀ i,i ≤ r → Ar37 m n i zC)
    (qv:Ar49 m n (r + 1)),
    ∃ next,(∀ i,i ≤ r → next i = zC i) ∧ Ar40 m n (r + 1) next
private def Powers:Prop :=
  ∀ (m n:ℕ) (hm:2 ≤ m) (hn:Odd n)
    (zF:557 ≤ n) (r:ℕ) (hr:1 ≤ r)
    (zC:ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (zP:∀ i,i ≤ r → Ar37 m n i zC)
    (qO:Ar38 m n (r + 1) zC),
    RankHypotheses m n (r + 1) zC
theorem combine:Normalization → Geometry → Powers → StepCover.Tower := by
  intro ZiX ZiY Zo3
  apply buildRankTower
  intro m n hm hn zF r hr zC zP
  have qv := ZiX m n hm hn zF r hr zC zP
  obtain ⟨next,Z4,Jj⟩ :=
    ZiY m n hm hn zF r hr zC zP qv
  have zvi:∀ i,i ≤ r → Ar37 m n i next := by
    intro i hi
    apply (zP i hi).congr_upto
    intro j hj
    exact (Z4 j (hj.trans hi)).symm
  have zPN:∀ i,i ≤ r + 1 - 1 → Ar38 m n i next := by
    intro i hi
    exact (zvi i (by omega)).toAr38
  have qO:Ar38 m n (r + 1) next := by
    refine {
      pf_image := qv.image
      pf_nested := qv.nested
      pf_rel_inv := bl1782 n (r + 1) (by omega) (by omega) zPN
      pf_rel_rotate := bl1783 m n hm hn zF (r + 1) (by omega) zPN
      pf_rel_disjoint := ?_
      pf_rel_zero := ?_
      pf_rel_power := ?_
      pf_immediate := qv.immediate
      pf_smallCancellation := bl1785 m n hm hn zF (r + 1) zPN
      pf_fixed := qv.fixed
      pf_inv := qv.inv
      pf_classify := qv.classify
      pf_subword_ne_one := qv.subword_ne_one
      pf_triangle := Jj.triangle
      pf_triangle_zero := ?_
      pf_extend := Jj.extend
      pf_prefix_triangle := Jj.prefix_triangle }
    · intro i hi
      exact bl1781 n (by omega) i (r + 1) hi
    · intro Vh
      omega
    · intro _ x hx
      exact bl1775 n (r + 1) (by omega) (by omega) x hx
    · intro Vh
      omega
  have VZ := Zo3 m n hm hn zF r hr next zvi qO
  refine ⟨next,Z4,?_⟩
  intro i hi
  by_cases hold:i ≤ r
  · exact zvi i hold
  · have zyS:i = r + 1 := by omega
    subst i
    exact {
      toRankHypotheses := VZ
      pf_rankOne_sides := fun _ => (zvi r le_rfl).rankOne_sides hr }
end StepNormalization
namespace ART
private def ThueMorseSeq:Nat → Bool :=
  Nat.binaryRec (motive := fun _ => Bool) false (fun b _ previous => b ^^ previous)
namespace ThueMorseSeq
@[simp] theorem even (n:Nat):ThueMorseSeq (2 * n) = ThueMorseSeq n := by
  change Nat.binaryRec (motive := fun _ => Bool) false
    (fun b _ previous => b ^^ previous) (Nat.bit false n) = _
  rw [Nat.binaryRec_eq false n (Or.inl rfl)]
  exact Bool.false_xor _
@[simp] theorem odd (n:Nat):ThueMorseSeq (2 * n + 1) = !ThueMorseSeq n := by
  change Nat.binaryRec (motive := fun _ => Bool) false
    (fun b _ previous => b ^^ previous) (Nat.bit true n) = _
  rw [Nat.binaryRec_eq true n (Or.inl rfl)]
  exact Bool.true_xor _
theorem even_ne_succ (n:Nat) :
    ThueMorseSeq (2 * n) ≠ ThueMorseSeq (2 * n + 1) := by
  rw [even,odd]
  simp
theorem bl200 {a q j:Nat}
    (h:ThueMorseSeq (a + 2 * j) = ThueMorseSeq (a + 2 * q + 2 * j)) :
    ThueMorseSeq (a / 2 + j) = ThueMorseSeq (a / 2 + q + j) := by
  by_cases ha:a % 2 = 0
  · have ha':a = 2 * (a / 2) := by omega
    rw [ha',show 2 * (a / 2) + 2 * j = 2 * (a / 2 + j) by omega,
      show 2 * (a / 2) + 2 * q + 2 * j = 2 * (a / 2 + q + j) by omega,
      even,even] at h
    exact h
  · have ha':a = 2 * (a / 2) + 1 := by omega
    rw [ha',show 2 * (a / 2) + 1 + 2 * j = 2 * (a / 2 + j) + 1 by omega,
      show 2 * (a / 2) + 1 + 2 * q + 2 * j = 2 * (a / 2 + q + j) + 1 by omega,
      odd,odd] at h
    exact Bool.not_inj h
theorem bl57 {a p:Nat} (hp:p % 2 = 1)
    (h:∀ j,j ≤ p → ThueMorseSeq (a + j) = ThueMorseSeq (a + p + j))
    {j:Nat} (hj:j < p) :
    ThueMorseSeq (a + j) ≠ ThueMorseSeq (a + j + 1) := by
  by_cases ha:(a + j) % 2 = 0
  · have Zo4:a + j = 2 * ((a + j) / 2) := by omega
    rw [Zo4]
    exact even_ne_succ _
  · have Zo4:a + p + j = 2 * ((a + p + j) / 2) := by omega
    have vN := h j (by omega)
    have VZ := h (j + 1) (by omega)
    simp only [← Nat.add_assoc] at VZ
    rw [vN,VZ,Zo4]
    exact even_ne_succ _
theorem bl197 (f:Nat → Bool) (q:Nat)
    (h:∀ j,j < 2 * q + 1 → f j ≠ f (j + 1)) :
    f (2 * q + 1) = !f 0 := by
  induction q with
  | zero =>
      exact Bool.eq_not.mpr (h 0 (by omega)).symm
  | succ q ih =>
      have zP := ih (fun j hj => h j (by omega))
      have VZ:f (2 * q + 2) = !f (2 * q + 1) :=
        Bool.eq_not.mpr (h (2 * q + 1) (by omega)).symm
      have Yf:f (2 * q + 3) = !f (2 * q + 2) :=
        Bool.eq_not.mpr (h (2 * q + 2) (by omega)).symm
      rw [show 2 * (q + 1) + 1 = 2 * q + 3 by omega,Yf,VZ,Bool.not_not]
      exact zP
theorem not_odd_period {a p:Nat} (hp:p % 2 = 1)
    (h:∀ j,j ≤ p → ThueMorseSeq (a + j) = ThueMorseSeq (a + p + j)) :
    False := by
  have hp':p = 2 * (p / 2) + 1 := by omega
  have Yf := bl197 (fun j => ThueMorseSeq (a + j)) (p / 2)
    (fun j hj => bl57 hp h (by omega:j < p))
  rw [← hp',Nat.add_zero] at Yf
  have Jh:ThueMorseSeq (a + p) = ThueMorseSeq a := by
    simpa only [Nat.add_zero] using (h 0 (by omega)).symm
  have hne:ThueMorseSeq (a + p) ≠ ThueMorseSeq a := Bool.eq_not.mp Yf
  contradiction
theorem overlapFree (a p:Nat) (hp:0 < p) :
    ∃ j,j ≤ p ∧ ThueMorseSeq (a + j) ≠ ThueMorseSeq (a + p + j) := by
  induction p using Nat.strong_induction_on generalizing a with
  | h p ih =>
      by_contra hbad
      have h:∀ j,j ≤ p → ThueMorseSeq (a + j) = ThueMorseSeq (a + p + j) := by
        intro j hj
        by_contra hne
        have hex:∃ j,j ≤ p ∧ ThueMorseSeq (a + j) ≠ ThueMorseSeq (a + p + j) :=
          ⟨j,hj,hne⟩
        contradiction
      by_cases Zo4:p % 2 = 0
      · have hp':p = 2 * (p / 2) := by omega
        obtain ⟨j,hj,hne⟩ := ih (p / 2) (by omega) (a / 2) (by omega)
        have Jh := h (2 * j) (by omega)
        rw [hp'] at Jh
        have heq := bl200 Jh
        contradiction
      · exact not_odd_period (by omega) h
end ThueMorseSeq
end ART
namespace ART
theorem exists_overlapFree_binary :
    ∃ s:ℕ → Bool,∀ start period,0 < period →
      ∃ j,j ≤ period ∧ s (start + j) ≠ s (start + period + j) := by
  use ThueMorseSeq
  exact ThueMorseSeq.overlapFree
end ART
theorem periodCover:StepCover.Cover := by
  intro R C rule
  have cover:∀ a:FreeGroup (Fin 2),IsPrimitive a →
      (∀ i,∃ A ∈ C i,(List.replicate 15 a.toWord).flatten <:+: A.toWord) →
      ∃ r,a ^ 557 ∈ R r := by
    intro a
    induction a using WellFounded.induction (measure (fun x:FreeGroup (Fin 2) => x.toWord.length)).wf with
    | h a ih =>
      intro ha hocc
      by_contra zay
      have earlier:∀ b ∈ {b | IsPrimitive b ∧ Ar9 b a},
          ∃ r,b ^ 557 ∈ R r := by
        intro b hb
        apply ih b (bl905 hb.1 hb.2) hb.1
        intro i
        obtain ⟨A,hA,haA⟩ := hocc i
        exact ⟨A,hA,bl1148 hb.2 haA⟩
      obtain ⟨k,hk⟩ := bl722 (bl744 a)
        (fun b r => b ^ 557 ∈ R r) earlier
      apply zay
      refine ⟨max 3 k,rule a ha hocc (fun j hj => zay ⟨j,hj⟩) _ (le_max_left _ _) ?_⟩
      intro b hb hba
      obtain ⟨j,hj,hjb⟩ := hk b ⟨hb,hba⟩
      exact ⟨j,hj.trans_le (le_max_right _ _),hjb⟩
  intro b hb hcyc hocc
  obtain ⟨a,k,ha,hk,vF⟩ := bl431 b hb
  have hac:FreeGroup.IsCyclicallyReduced a.toWord := by
    apply bl189 a k hk
    rw [← vF]
    exact hcyc
  have zpm:(List.replicate 15 b.toWord).flatten =
      (List.replicate (k * 15) a.toWord).flatten := by
    calc
      _ = (b ^ 15).toWord := (bl1902 b hcyc 15).symm
      _ = (a ^ (k * 15)).toWord := by rw [vF,pow_mul]
      _ = _ := bl1902 a hac (k * 15)
  have Z4:(List.replicate 15 a.toWord).flatten <+:
      (List.replicate 15 b.toWord).flatten := by
    rw [zpm]
    apply bl756
    omega
  have ZIj:∀ i,∃ A ∈ C i,
      (List.replicate 15 a.toWord).flatten <:+: A.toWord := by
    intro i
    obtain ⟨A,hA,hsub⟩ := hocc i
    exact ⟨A,hA,Z4.isInfix.trans hsub⟩
  obtain ⟨r,hr⟩ := cover a ha ZIj
  have hmem:a ^ 557 ∈ Subgroup.normalClosure (⋃ r,R r) :=
    Subgroup.subset_normalClosure (Set.mem_iUnion.mpr ⟨r,hr⟩)
  have hpow:b ^ 557 = (a ^ 557) ^ k := by
    rw [vF,← pow_mul,← pow_mul,Nat.mul_comm k 557]
  rw [hpow]
  exact Subgroup.pow_mem _ hmem k
open ART
theorem lengthBound:StepCover.Short := by
  intro x hx a ha k u ZA ZH
  have jv:0 < a.toWord.length := List.length_pos_iff.mpr
    (fun h => ha (FreeGroup.toWord_eq_nil_iff.mp h))
  by_contra! hnat
  obtain ⟨P,Q,hcut,hup⟩ := bl268 a.toWord u k ZA
  have zCs:(Q ++ P).length = a.toWord.length := by
    simp only [hcut,List.length_append,Nat.add_comm]
  have zDH:(List.replicate 3 (Q ++ P)).flatten <+: u := by
    apply List.prefix_of_prefix_length_le
      (bl756 (Q ++ P) (by omega:3 ≤ k + 1 + 3))
      (hup.trans (bl756 (Q ++ P) (by omega:k + 1 ≤ k + 1 + 3)))
    simpa only [List.length_flatten,List.map_replicate,List.sum_replicate,
      nsmul_eq_mul,Nat.cast_id,zCs] using hnat
  exact hx (Q ++ P) (List.length_pos_iff.mp (zCs.symm ▸ jv))
    (zDH.isInfix.trans ZH)
namespace ART
private structure Ar29 (m n s:ℕ):Prop where
  pf_nested:canonicalWords (m := m) n s ⊆ canonicalWords n (s - 1)
  pf_immediate:∀ x ∈ canonicalWords (m := m) n (s - 1),
    ¬Ar5 n s ((n:ℚ) / 2 - 5 * 15 - 2) x → x ∈ canonicalWords n s
  pf_inv:∀ x ∈ canonicalWords (m := m) n s,x⁻¹ ∈ canonicalWords n s
  pf_bounded:∀ x ∈ canonicalWords (m := m) n s,
    ¬Ar5 n s ((n:ℚ) / 2 + 46) x
theorem Ar29.nested:type_of% @Ar29.pf_nested := @Ar29.pf_nested
theorem Ar29.immediate:type_of% @Ar29.pf_immediate := @Ar29.pf_immediate
theorem Ar29.inv:type_of% @Ar29.pf_inv := @Ar29.pf_inv
theorem Ar29.bounded:type_of% @Ar29.pf_bounded := @Ar29.pf_bounded
theorem Ar29.build:type_of% @Ar29.mk := @Ar29.mk
end ART
namespace ART
private abbrev Ar14 {m:ℕ} (n r:ℕ) (A:FreeGroup (Fin m))
    (x y:List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)):Prop :=
    Ar11 n r A x.1 x.2.1 x.2.2 ∧
        Ar11 n r A y.1 y.2.1 y.2.2 ∧
        ∃ M:List (Fin m × Bool),∃ d:FreeGroup (Fin m),d ^ n ∈ rankRels n r ∧
          y.1 = x.1 ++ x.2.1 ++ M ∧ x.2.2 = M ++ y.2.1 ++ y.2.2 ∧
          (List.replicate 15 d.toWord).flatten <:+: M
theorem bl867 {m:ℕ} (n r:ℕ) (A:FreeGroup (Fin m))
    (x y:List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)) :
    Ar14 n r A x y ↔
      Ar11 n r A x.1 x.2.1 x.2.2 ∧
      Ar11 n r A y.1 y.2.1 y.2.2 ∧
      ∃ M:List (Fin m × Bool),∃ d:FreeGroup (Fin m),d ^ n ∈ rankRels n r ∧
        y.1 = x.1 ++ x.2.1 ++ M ∧ x.2.2 = M ++ y.2.1 ++ y.2.2 ∧
        (List.replicate 15 d.toWord).flatten <:+: M := by
  rfl
theorem Ar14.left_max {m n r:ℕ} {A:FreeGroup (Fin m)}
    {x y:List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    (h:Ar14 n r A x y):Ar11 n r A x.1 x.2.1 x.2.2 :=
  ((bl867 n r A x y).mp h).1
theorem Ar14.right_max {m n r:ℕ} {A:FreeGroup (Fin m)}
    {x y:List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    (h:Ar14 n r A x y):Ar11 n r A y.1 y.2.1 y.2.2 :=
  ((bl867 n r A x y).mp h).2.1
theorem Ar14.end_lt_start {m n r:ℕ} (hn:0 < n) {A:FreeGroup (Fin m)}
    {x y:List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    (h:Ar14 n r A x y):x.1.length + x.2.1.length < y.1.length := by
  obtain ⟨hx,_,M,d,hd,hL,_,hgap⟩ := (bl867 n r A x y).mp h
  have hr := ((bl850 n r A x.1 x.2.1 x.2.2).mp hx).1
  have zPP:0 < d.toWord.length := List.length_pos_iff.mpr (fun Vh =>
    (bl1803 n r hn hr d hd).1.ne_one (FreeGroup.toWord_eq_nil_iff.mp Vh))
  have z1U := hgap.length_le
  simp only [List.length_flatten,List.map_replicate,List.sum_replicate,nsmul_eq_mul,Nat.cast_id] at z1U
  have zjz := congrArg List.length hL
  simp only [List.length_append] at zjz
  omega
theorem Ar14.start_lt {m n r:ℕ} (hn:0 < n) {A:FreeGroup (Fin m)}
    {x y:List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    (h:Ar14 n r A x y):x.1.length < y.1.length := by
  have hsep := h.end_lt_start hn
  omega
end ART
namespace ART
theorem bl811 (n k d u:ℕ) (hk:k ≤ 2)
    (hlo:78 * d ≤ u) (hhi:u ≤ (n - 123) * d) :
    (16 + 31 * k) * d ≤ u ∧ u ≤ (n - (61 + 31 * k)) * d := by
  constructor
  · exact (Nat.mul_le_mul_right d (by omega:16 + 31 * k ≤ 78)).trans hlo
  · exact hhi.trans (Nat.mul_le_mul_right d (by omega:n - 123 ≤ n - (61 + 31 * k)))
theorem bl1678 (n k d u v:ℕ)
    (hn:557 ≤ n) (hk:0 < k) (hk₂:k ≤ 2)
    (hlo:(16 + 31 * k) * d ≤ u) (hhi:u ≤ (n - (61 + 31 * k)) * d)
    (hchange₁:u < v + 31 * d) (hchange₂:v < u + 31 * d) :
    (16 + 31 * (k - 1)) * d ≤ v ∧ v ≤ (n - (61 + 31 * (k - 1))) * d := by
  have hlow:(16 + 31 * k) * d = (16 + 31 * (k - 1)) * d + 31 * d := by
    rw [← Nat.add_mul]
    congr 1
    omega
  have zbX:(n - (61 + 31 * (k - 1))) * d = (n - (61 + 31 * k)) * d + 31 * d := by
    rw [← Nat.add_mul]
    congr 1
    omega
  rw [hlow] at hlo
  rw [zbX]
  constructor <;> omega
theorem bl1676 (n k d u seed l t q:ℕ)
    (hn:557 ≤ n) (hk:k ≤ 2)
    (hhi:u ≤ (n - (61 + 31 * k)) * d)
    (zlL:(n - 30) * d < u + seed)
    (zn8:l + t = 16 * k * d) (hq:q ≤ 31 + 15 * k) :
    q * d + l + t ≤ seed := by
  have vI:(n - 30) * d = (n - (61 + 31 * k)) * d + (31 + 31 * k) * d := by
    rw [← Nat.add_mul]
    congr 1
    omega
  have zcG:q * d + l + t ≤ (31 + 31 * k) * d := by
    calc
      q * d + l + t = q * d + (l + t) := by omega
      _ = q * d + 16 * k * d := by rw [zn8]
      _ ≤ (31 + 15 * k) * d + 16 * k * d := Nat.add_le_add_right (Nat.mul_le_mul_right d hq) _
      _ = (31 + 31 * k) * d := by ring
  rw [vI] at zlL
  omega
end ART
namespace ART
section Consequences
variable {ι:Type*} [LinearOrder ι] {m n r:ℕ} {E:ι → ι → Prop} [DecidableRel E]
  {S:Finset ι} {zH:ι → ℕ} {ZJ:ι → List (Fin m × Bool)}
  {z8:ι → FreeGroup (Fin m)} {A:FreeGroup (Fin m)}
  {occ:ι → List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
  {roots:ι → FreeGroup (Fin m)} {v5 QS:ι → List (Fin m × Bool)}
  (h:Ar60 m n r E S zH ZJ z8 A occ roots v5 QS)
include h
theorem Ar60.degree_pos_of_adj {i j:ι} (hi:i ∈ S) (hij:E i j) :
    0 < (S.filter (E j)).card :=
  Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,h.symmetric i j hij⟩⟩
theorem Ar60.sixteen_periods {j:ι} (hj:j ∈ S) :
    16 * (roots j).toWord.length ≤ (occ j).2.1.length := by
  rw [h.period_length j hj]
  exact (Nat.mul_le_mul_right (zH j) (by omega:16 ≤ 16 + 31 * (S.filter (E j)).card)).trans (h.lower j hj)
theorem Ar60.fortyseven_periods_of_adj {i j:ι}
    (hi:i ∈ S) (hj:j ∈ S) (hij:E i j) :
    47 * (roots j).toWord.length ≤ (occ j).2.1.length := by
  have zlQ := h.degree_pos_of_adj hi hij
  rw [h.period_length j hj]
  exact (Nat.mul_le_mul_right (zH j) (by omega:47 ≤ 16 + 31 * (S.filter (E j)).card)).trans (h.lower j hj)
theorem Ar60.upper_le_n_sub_fortysix {j:ι} (hj:j ∈ S) :
    (occ j).2.1.length ≤ (n - 46) * (roots j).toWord.length := by
  rw [h.period_length j hj]
  exact (h.upper j hj).trans (Nat.mul_le_mul_right (zH j)
    (by omega:n - (61 + 31 * (S.filter (E j)).card) ≤ n - 46))
theorem Ar60.bounds_after_adjacent_step (hn:557 ≤ n) {i j:ι}
    (hi:i ∈ S) (hj:j ∈ S) (hij:E i j) (v:List (Fin m × Bool))
    (V7:(occ j).2.1.length < v.length + 31 * zH j)
    (hchange':v.length < (occ j).2.1.length + 31 * zH j) :
    (16 + 31 * ((S.erase i).filter (E j)).card) * zH j ≤ v.length ∧
      v.length ≤ (n - (61 + 31 * ((S.erase i).filter (E j)).card)) * zH j := by
  have hmem:i ∈ S.filter (E j) := Finset.mem_filter.mpr ⟨hi,h.symmetric i j hij⟩
  rw [Finset.filter_erase,Finset.card_erase_of_mem hmem]
  exact bl1678 n (S.filter (E j)).card (zH j)
    (occ j).2.1.length v.length hn (h.degree_pos_of_adj hi hij) (h.degree_bound j hj)
    (h.lower j hj) (h.upper j hj) V7 hchange'
end Consequences
end ART
namespace ART
theorem bl1154 {α:Type*} (a u:List α) (K N:ℕ)
    (hu:u <+: (List.replicate K a).flatten) (hlen:u.length ≤ N * a.length) :
    u <+: (List.replicate N a).flatten := by
  apply List.prefix_of_prefix_length_le
    (hu.trans (bl756 a (by omega:K ≤ K + N)))
    (bl756 a (by omega:N ≤ K + N))
  simpa only [List.length_flatten,List.map_replicate,List.sum_replicate,
    nsmul_eq_mul,Nat.cast_id] using hlen
end ART
namespace ART
theorem bl198 {m:ℕ} (n j:ℕ)
    (hn:16 ≤ n) (hj:0 < j) (a b:FreeGroup (Fin m))
    (ha:a ^ n ∈ rankRels n j) (hb:b ^ n ∈ rankRels n j)
    (u:List (Fin m × Bool)) (K M:ℕ)
    (hua:u <+: (List.replicate K a.toWord).flatten)
    (hub:u <+: (List.replicate M b.toWord).flatten)
    (qQ:16 * a.toWord.length ≤ u.length):a = b := by
  by_contra hne
  have Vd := (bl1803 n j (by omega) hj a ha).2
  have zad := (bl1803 n j (by omega) hj b hb).2
  let l := 16 * min a.toWord.length b.toWord.length
  let c := u.take l
  have ZIk:l ≤ u.length :=
    (Nat.mul_le_mul_left 16 (min_le_left _ _)).trans qQ
  have J7:c.length = l := by
    simp only [c,List.length_take,Nat.min_eq_left ZIk]
  have hcu:c <+: u := List.take_prefix l u
  have hla:c.length ≤ n * a.toWord.length := by
    rw [J7]
    exact (Nat.mul_le_mul_left 16 (min_le_left _ _)).trans
      (Nat.mul_le_mul_right a.toWord.length hn)
  have hlb:c.length ≤ n * b.toWord.length := by
    rw [J7]
    exact (Nat.mul_le_mul_left 16 (min_le_right _ _)).trans
      (Nat.mul_le_mul_right b.toWord.length hn)
  have hca:c <+: (a ^ n).toWord := by
    rw [bl1902 a Vd n]
    exact bl1154 a.toWord c K n (hcu.trans hua) hla
  have hcb:c <+: (b ^ n).toWord := by
    rw [bl1902 b zad n]
    exact bl1154 b.toWord c M n (hcu.trans hub) hlb
  by_cases z6M:a.toWord.length ≤ b.toWord.length
  · have ZV := bl1784 n j (by omega) hj
      a b ha hb hne z6M c hca hcb
    have hlt := (lt_min_iff.mp ZV).1
    rw [J7] at hlt
    dsimp only [l] at hlt
    rw [min_eq_left z6M] at hlt
    exact (Nat.lt_irrefl _) hlt
  · have ZqO:b.toWord.length ≤ a.toWord.length := by omega
    have ZV := bl1784 n j (by omega) hj
      b a hb ha (Ne.symm hne) ZqO c hcb hca
    have hlt := (lt_min_iff.mp ZV).1
    rw [J7] at hlt
    dsimp only [l] at hlt
    rw [min_eq_right ZqO] at hlt
    exact (Nat.lt_irrefl _) hlt
end ART
namespace ART
theorem bl218 (m n:ℕ) (hm:2 ≤ m) (hn:Odd n)
    (zF:557 ≤ n) (j:ℕ) (hj:0 < j)
    {zC:ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (zP:∀ i,i ≤ j - 1 → Ar38 m n i zC)
    (a:FreeGroup (Fin m)) (ha:a ^ n ∈ rankRels n j)
    (u:List (Fin m × Bool)) (K:ℕ)
    (hu:u <:+: (List.replicate K a.toWord).flatten) :
    ∃ b:FreeGroup (Fin m),∃ N:ℕ,b ^ n ∈ rankRels n j ∧
      b.toWord.length = a.toWord.length ∧ List.IsRotated b.toWord a.toWord ∧
        u <+: (List.replicate N b.toWord).flatten := by
  have Vd := (bl1803 n j (by omega) hj a ha).2
  obtain ⟨P,Q,hcut,hup⟩ := bl268 a.toWord u K hu
  have zA2:a.toWord.rotate P.length = Q ++ P := by
    rw [hcut,List.rotate_append_length_eq]
  have ZiZ := bl191 a.toWord Vd P.length
  rw [zA2] at ZiZ
  let b:FreeGroup (Fin m) := FreeGroup.mk (Q ++ P)
  have zpm:b.toWord = Q ++ P := by
    rw [FreeGroup.toWord_mk,ZiZ.isReduced.reduce_eq]
  have hrel := bl1783 m n hm hn zF j hj zP (a ^ n) ha P.length
  rw [← bl1143 a Vd n P.length,zA2] at hrel
  refine ⟨b,K + 1,hrel,?_,?_,?_⟩
  · simp only [zpm,hcut,List.length_append,Nat.add_comm]
  · rw [zpm,hcut]
    exact List.isRotated_append
  · rw [zpm]
    exact hup
theorem bl217 (m n:ℕ) (hm:2 ≤ m) (hn:Odd n)
    (zF:557 ≤ n) (j:ℕ) (hj:0 < j)
    {zC:ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (zP:∀ i,i ≤ j - 1 → Ar38 m n i zC)
    (a:FreeGroup (Fin m)) (ha:a ^ n ∈ rankRels n j)
    (u:List (Fin m × Bool)) (K:ℕ)
    (hu:u <:+: (List.replicate K a.toWord).flatten) :
    ∃ b:FreeGroup (Fin m),∃ N:ℕ,b ^ n ∈ rankRels n j ∧
      b.toWord.length = a.toWord.length ∧ u <+: (List.replicate N b.toWord).flatten := by
  obtain ⟨b,N,hb,hlen,_,Z4⟩ := bl218
    m n hm hn zF j hj zP a ha u K hu
  exact ⟨b,N,hb,hlen,Z4⟩
theorem bl1540 (m n:ℕ) (hm:2 ≤ m) (hn:Odd n)
    (zF:557 ≤ n) (j:ℕ) (hj:0 < j)
    {zC:ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (zP:∀ i,i ≤ j - 1 → Ar38 m n i zC)
    (a b:FreeGroup (Fin m)) (ha:a ^ n ∈ rankRels n j) (hb:b ^ n ∈ rankRels n j)
    (u:List (Fin m × Bool)) (K M:ℕ)
    (hua:u <+: (List.replicate K a.toWord).flatten)
    (hub:u <:+: (List.replicate M b.toWord).flatten)
    (qQ:16 * a.toWord.length ≤ u.length):b.toWord.length = a.toWord.length := by
  obtain ⟨c,N,hc,J7,huc⟩ := bl217
    m n hm hn zF j hj zP b hb u M hub
  have heq := bl198 n j (by omega) hj a c ha hc u K N hua huc qQ
  exact J7.symm.trans (congrArg (fun z:FreeGroup (Fin m) => z.toWord.length) heq.symm)
end ART
namespace ART
theorem bl336 {m:ℕ} (n j:ℕ) (hj:0 < j)
    (A:FreeGroup (Fin m)) (L u R:List (Fin m × Bool))
    (ZH:A.toWord = L ++ u ++ R)
    (ZA:∃ a:FreeGroup (Fin m),∃ K:ℕ,a ^ n ∈ rankRels n j ∧
      u <+: (List.replicate K a.toWord).flatten) :
    ∃ L' u' R':List (Fin m × Bool),
      Ar11 n j A L' u' R' ∧ L'.length ≤ L.length ∧
        L.length + u.length ≤ L'.length + u'.length := by
  classical
  let P:ℕ → Prop := fun k => ∃ L' u' R':List (Fin m × Bool),
    A.toWord = L' ++ u' ++ R' ∧
    (∃ a:FreeGroup (Fin m),∃ K:ℕ,a ^ n ∈ rankRels n j ∧
      u' <+: (List.replicate K a.toWord).flatten) ∧
    L'.length ≤ L.length ∧ L.length + u.length ≤ L'.length + u'.length ∧ u'.length = k
  have zF (V W Z:List (Fin m × Bool)) (h:A.toWord = V ++ W ++ Z) :
      W.length ≤ A.toWord.length := by
    have hlen := congrArg List.length h
    simp only [List.length_append] at hlen
    omega
  have qB:P u.length := ⟨L,u,R,ZH,ZA,le_rfl,le_rfl,rfl⟩
  obtain ⟨L',u',R',hword',hperiod',ZQ,ZK,hlen⟩ :=
    Nat.findGreatest_spec (zF L u R ZH) qB
  refine ⟨L',u',R',(bl850 n j A L' u' R').mpr
    ⟨hj,hword',hperiod',?_⟩,ZQ,ZK⟩
  intro V W Z hword'' hperiod'' hleft' hright'
  have hW:P W.length := ⟨V,W,Z,hword'',hperiod'',
    hleft'.trans ZQ,ZK.trans hright',rfl⟩
  have hle := Nat.le_findGreatest (zF V W Z hword'') hW
  rwa [← hlen] at hle
end ART
namespace ART
theorem bl787 {α:Type*} (U V W:List α) (p:ℕ)
    (hUV:List.HasPeriod (U ++ V) p) (hVW:List.HasPeriod (V ++ W) p)
    (znJ:p ≤ V.length):List.HasPeriod (U ++ V ++ W) p := by
  apply List.hasPeriod_iff_getElem?.mpr
  intro i hi
  have hlen := hi
  simp only [List.length_append] at hlen
  by_cases vN:i + p < (U ++ V).length
  · have hiUV:i < (U ++ V).length := by omega
    rw [List.getElem?_append_left hiUV,List.getElem?_append_left vN]
    apply List.hasPeriod_iff_getElem?.mp hUV i
    omega
  · have hiU:U.length ≤ i := by
      simp only [List.length_append] at vN
      omega
    have gT:i - U.length < (V ++ W).length - p := by
      simp only [List.length_append]
      omega
    calc
      (U ++ V ++ W)[i]? = (V ++ W)[i - U.length]? := by
        rw [List.append_assoc,List.getElem?_append_right hiU]
      _ = (V ++ W)[i - U.length + p]? := List.hasPeriod_iff_getElem?.mp hVW _ gT
      _ = (U ++ V ++ W)[i + p]? := by
        rw [List.append_assoc,List.getElem?_append_right (by omega:U.length ≤ i + p)]
        congr 1
        omega
theorem bl1153 {α:Type*} (a w:List α)
    (ha:a ≠ []) (haw:a <+: w) (hp:List.HasPeriod w a.length) :
    w <+: (List.replicate (w.length + 1) a).flatten := by
  let v := (List.replicate (w.length + 1) a).flatten
  have jv:0 < a.length := List.length_pos_iff.mpr ha
  have hav:a <+: v := by
    have h := bl756 a (show 1 ≤ w.length + 1 by omega)
    simpa only [v,List.replicate_succ,List.replicate_zero,List.flatten_cons,
      List.flatten_nil,List.append_nil] using h
  have hpv:List.HasPeriod v a.length := bl790 a _
  have qG:w.length + 1 ≤ v.length := by
    have h := Nat.mul_le_mul_left (w.length + 1) (show 1 ≤ a.length by omega)
    simpa only [v,List.length_flatten,List.map_replicate,List.sum_replicate,
      nsmul_eq_mul,Nat.cast_id,mul_one] using h
  apply List.prefix_iff_getElem?.mpr
  intro i hi
  have ZC2:i % a.length < a.length := Nat.mod_lt _ jv
  have hiv:i < v.length := by omega
  calc
    v[i]? = v[i % a.length]? := (List.HasPeriod.getElem?_mod a.length i v hpv hiv).symm
    _ = some a[i % a.length] := List.prefix_iff_getElem?.mp hav _ ZC2
    _ = w[i % a.length]? := (List.prefix_iff_getElem?.mp haw _ ZC2).symm
    _ = w[i]? := List.HasPeriod.getElem?_mod a.length i w hp hi
    _ = some w[i] := List.getElem?_eq_getElem hi
theorem bl646 {α:Type*} (a w:List α)
    (ha:a ≠ []) (haw:a <+: w) (hp:List.HasPeriod w a.length) :
    ∃ K:ℕ,w <+: (List.replicate K a).flatten :=
  ⟨w.length + 1,bl1153 a w ha haw hp⟩
end ART
namespace ART
theorem Ar11.eq_of_interval_containment {m n j:ℕ}
    (A:FreeGroup (Fin m)) (L₁ u₁ R₁ L₂ u₂ R₂:List (Fin m × Bool))
    (hmax₁:Ar11 n j A L₁ u₁ R₁)
    (hmax₂:Ar11 n j A L₂ u₂ R₂)
    (qB:L₁.length ≤ L₂.length)
    (hend:L₂.length + u₂.length ≤ L₁.length + u₁.length) :
    L₁ = L₂ ∧ u₁ = u₂ ∧ R₁ = R₂ := by
  obtain ⟨_,hword₁,hperiod₁,_⟩ :=
    (bl850 n j A L₁ u₁ R₁).mp hmax₁
  obtain ⟨_,hword₂,_,hbound₂⟩ :=
    (bl850 n j A L₂ u₂ R₂).mp hmax₂
  have hlen := hbound₂ L₁ u₁ R₁ hword₁ hperiod₁ qB hend
  have hleft₁:L₁ <+: A.toWord :=
    ⟨u₁ ++ R₁,by simpa only [List.append_assoc] using hword₁.symm⟩
  have hleft₂:L₂ <+: A.toWord :=
    ⟨u₂ ++ R₂,by simpa only [List.append_assoc] using hword₂.symm⟩
  have hLeq:L₁ = L₂ :=
    (List.prefix_of_prefix_length_le hleft₁ hleft₂ qB).eq_of_length (by omega)
  subst L₂
  have XC:u₁ ++ R₁ = u₂ ++ R₂ := by
    apply List.append_cancel_left (as := L₁)
    simpa only [List.append_assoc] using hword₁.symm.trans hword₂
  have Z4:u₁ <+: u₂ ++ R₂ := by
    rw [← XC]
    exact List.prefix_append _ _
  have hueq:u₁ = u₂ :=
    (List.prefix_of_prefix_length_le Z4 (List.prefix_append _ _) hlen).eq_of_length (by omega)
  subst u₂
  exact ⟨rfl,rfl,List.append_cancel_left XC⟩
theorem Ar11.right_extension_eq_nil {m n j:ℕ}
    (A:FreeGroup (Fin m)) (L U V W R T:List (Fin m × Bool))
    (hmax:Ar11 n j A L (U ++ V) R)
    (a:FreeGroup (Fin m)) (ha:a ^ n ∈ rankRels n j)
    (han:a.toWord ≠ []) (K:ℕ)
    (vN:U ++ V <+: (List.replicate K a.toWord).flatten)
    (gT:List.HasPeriod (V ++ W) a.toWord.length)
    (znJ:a.toWord.length ≤ V.length)
    (zDM:A.toWord = L ++ (U ++ V ++ W) ++ T):W = [] := by
  have z0S:List.HasPeriod (U ++ V) a.toWord.length :=
    (bl790 a.toWord K).artFactor vN.isInfix
  have ZA := bl787 U V W a.toWord.length z0S gT znJ
  have jv:0 < a.toWord.length := List.length_pos_iff.mpr han
  have hK:0 < K := by
    have hlen := vN.length_le
    simp only [List.length_append,List.length_flatten,List.map_replicate,
      List.sum_replicate,nsmul_eq_mul,Nat.cast_id] at hlen
    by_contra Vh
    have ZC3:K = 0 := by omega
    rw [ZC3,zero_mul] at hlen
    omega
  have Zxe:a.toWord <+: (List.replicate K a.toWord).flatten := by
    have h := bl756 a.toWord (show 1 ≤ K by omega)
    simpa only [List.replicate_succ,List.replicate_zero,List.flatten_cons,
      List.flatten_nil,List.append_nil] using h
  have Zo5:a.toWord <+: U ++ V :=
    List.prefix_of_prefix_length_le Zxe vN (by simp only [List.length_append]; omega)
  have Zxf:a.toWord <+: U ++ V ++ W :=
    Zo5.trans (List.prefix_append _ _)
  obtain ⟨N,zbV⟩ := bl646 a.toWord (U ++ V ++ W)
    han Zxf ZA
  have zF := ((bl850 n j A L (U ++ V) R).mp hmax).2.2.2
    L (U ++ V ++ W) T zDM ⟨a,N,ha,zbV⟩ le_rfl (by
      simp only [List.length_append]
      omega)
  apply List.length_eq_zero_iff.mp
  simp only [List.length_append] at zF
  omega
theorem Ar11.exists_period_length_eq_of_long_infix
    (m n:ℕ) (hm:2 ≤ m) (hn:Odd n) (zF:557 ≤ n) (j:ℕ)
    {zC:ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (zP:∀ i,i ≤ j - 1 → Ar38 m n i zC)
    (A:FreeGroup (Fin m)) (L v R:List (Fin m × Bool))
    (hmax:Ar11 n j A L v R)
    (a:FreeGroup (Fin m)) (ha:a ^ n ∈ rankRels n j)
    (u:List (Fin m × Bool)) (K:ℕ)
    (hu:u <+: (List.replicate K a.toWord).flatten)
    (qQ:16 * a.toWord.length ≤ u.length) (hsub:u <:+: v) :
    ∃ b:FreeGroup (Fin m),∃ N:ℕ,b ^ n ∈ rankRels n j ∧
      v <+: (List.replicate N b.toWord).flatten ∧ b.toWord.length = a.toWord.length := by
  obtain ⟨hj,_,⟨b,N,hb,hv⟩,_⟩ :=
    (bl850 n j A L v R).mp hmax
  refine ⟨b,N,hb,hv,?_⟩
  exact bl1540 m n hm hn zF j hj zP
    a b ha hb u K N hu (hsub.trans hv.isInfix) qQ
theorem Ar11.eq_of_long_overlap_decomposition
    (m n:ℕ) (hm:2 ≤ m) (hn:Odd n) (zF:557 ≤ n) (j:ℕ)
    {zC:ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (zP:∀ i,i ≤ j - 1 → Ar38 m n i zC)
    (A:FreeGroup (Fin m)) (L P V W R₁ R₂:List (Fin m × Bool))
    (hmax₁:Ar11 n j A L (P ++ V) R₁)
    (hmax₂:Ar11 n j A (L ++ P) (V ++ W) R₂)
    (zDM:A.toWord = L ++ (P ++ V ++ W) ++ R₂)
    (a:FreeGroup (Fin m)) (ha:a ^ n ∈ rankRels n j)
    (u:List (Fin m × Bool)) (K:ℕ)
    (hu:u <+: (List.replicate K a.toWord).flatten)
    (qQ:16 * a.toWord.length ≤ u.length) (hsub:u <:+: V) :
    L = L ++ P ∧ P ++ V = V ++ W ∧ R₁ = R₂ := by
  have hsub₁:u <:+: P ++ V := hsub.trans List.infix_append_right
  have hsub₂:u <:+: V ++ W := hsub.trans List.infix_append_left
  obtain ⟨b,N,hb,vN,j9⟩ := hmax₁.exists_period_length_eq_of_long_infix
    m n hm hn zF j zP A L (P ++ V) R₁ a ha u K hu qQ hsub₁
  obtain ⟨c,M,hc,gT,J7⟩ := hmax₂.exists_period_length_eq_of_long_infix
    m n hm hn zF j zP A (L ++ P) (V ++ W) R₂ a ha u K hu qQ hsub₂
  have zpt := (bl790 c.toWord M).artFactor gT.isInfix
  rw [J7,← j9] at zpt
  have hj := ((bl850 n j A L (P ++ V) R₁).mp hmax₁).1
  have zpi := (bl1803 n j (by omega) hj b hb).1
  have Zb9:b.toWord ≠ [] := fun h => zpi.ne_one (FreeGroup.toWord_eq_nil_iff.mp h)
  have hV:b.toWord.length ≤ V.length := by
    have hlen := hsub.length_le
    rw [j9]
    omega
  have hW := hmax₁.right_extension_eq_nil A L P V W R₁ R₂ b hb Zb9 N
    vN zpt hV zDM
  subst W
  have hmax₂':Ar11 n j A (L ++ P) V R₂ := by
    simpa only [List.append_nil] using hmax₂
  simpa only [List.append_nil] using
    hmax₁.eq_of_interval_containment A L (P ++ V) R₁ (L ++ P) V R₂ hmax₂'
      (by simp only [List.length_append]; omega)
      (by simp only [List.length_append]; omega)
theorem Ar11.eq_of_contains_long_occurrence
    (m n:ℕ) (hm:2 ≤ m) (hn:Odd n) (zF:557 ≤ n) (j:ℕ)
    {zC:ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (zP:∀ i,i ≤ j - 1 → Ar38 m n i zC)
    (A:FreeGroup (Fin m)) (L u R:List (Fin m × Bool))
    (ZH:A.toWord = L ++ u ++ R)
    (a:FreeGroup (Fin m)) (ha:a ^ n ∈ rankRels n j) (K:ℕ)
    (hu:u <+: (List.replicate K a.toWord).flatten)
    (qQ:16 * a.toWord.length ≤ u.length)
    (L₁ u₁ R₁ L₂ u₂ R₂:List (Fin m × Bool))
    (hmax₁:Ar11 n j A L₁ u₁ R₁)
    (hmax₂:Ar11 n j A L₂ u₂ R₂)
    (hleft₁:L₁.length ≤ L.length)
    (hright₁:L.length + u.length ≤ L₁.length + u₁.length)
    (hleft₂:L₂.length ≤ L.length)
    (hright₂:L.length + u.length ≤ L₂.length + u₂.length) :
    L₁ = L₂ ∧ u₁ = u₂ ∧ R₁ = R₂ := by
  have zqO:∀ L' u' R' M v S:List (Fin m × Bool),
      A.toWord = L' ++ u' ++ R' → A.toWord = M ++ v ++ S →
      M.length ≤ L'.length → L'.length + u'.length ≤ M.length + v.length → u' <:+: v := by
    intro L' u' R' M v S h₁ h₂ ZQ ZK
    have hp₁:L' <+: A.toWord := ⟨u' ++ R',by simpa only [List.append_assoc] using h₁.symm⟩
    have hp₂:M <+: A.toWord := ⟨v ++ S,by simpa only [List.append_assoc] using h₂.symm⟩
    obtain ⟨P,hP⟩ := List.prefix_of_prefix_length_le hp₂ hp₁ ZQ
    have XC:P ++ u' ++ R' = v ++ S := by
      apply List.append_cancel_left (as := M)
      simpa only [← hP,List.append_assoc] using h₁.symm.trans h₂
    have hlen := congrArg List.length hP
    simp only [List.length_append] at hlen
    have hpu:P ++ u' <+: v ++ S := ⟨R',XC⟩
    have hpuv := List.prefix_of_prefix_length_le hpu (List.prefix_append v S)
      (by simp only [List.length_append]; omega)
    exact List.infix_append_right.trans hpuv.isInfix
  have jw:∀ L₁ u₁ R₁ L₂ u₂ R₂:List (Fin m × Bool),
      A.toWord = L₁ ++ u₁ ++ R₁ → A.toWord = L₂ ++ u₂ ++ R₂ →
      L₁.length ≤ L₂.length → L₂.length ≤ L₁.length + u₁.length →
      L₁.length + u₁.length ≤ L₂.length + u₂.length →
      ∃ P V W:List (Fin m × Bool),L₂ = L₁ ++ P ∧ u₁ = P ++ V ∧
        u₂ = V ++ W ∧ R₁ = W ++ R₂ := by
    intro L₁ u₁ R₁ L₂ u₂ R₂ hw₁ hw₂ qB zGI hend
    have hp₁:L₁ <+: A.toWord := ⟨u₁ ++ R₁,by simpa only [List.append_assoc] using hw₁.symm⟩
    have hp₂:L₂ <+: A.toWord := ⟨u₂ ++ R₂,by simpa only [List.append_assoc] using hw₂.symm⟩
    obtain ⟨P,hP⟩ := List.prefix_of_prefix_length_le hp₁ hp₂ qB
    have XC:u₁ ++ R₁ = P ++ u₂ ++ R₂ := by
      apply List.append_cancel_left (as := L₁)
      simpa only [← hP,List.append_assoc] using hw₁.symm.trans hw₂
    have zeu := congrArg List.length hP
    simp only [List.length_append] at zeu
    have z8t:P <+: u₁ ++ R₁ := ⟨u₂ ++ R₂,by simpa only [List.append_assoc] using XC.symm⟩
    obtain ⟨V,hV⟩ := List.prefix_of_prefix_length_le z8t (List.prefix_append u₁ R₁) (by omega)
    have hmid:V ++ R₁ = u₂ ++ R₂ := by
      apply List.append_cancel_left (as := P)
      simpa only [← hV,List.append_assoc] using XC
    have zDO := congrArg List.length hV
    simp only [List.length_append] at zDO
    have ZC4:V <+: u₂ ++ R₂ := ⟨R₁,hmid⟩
    obtain ⟨W,hW⟩ := List.prefix_of_prefix_length_le ZC4 (List.prefix_append u₂ R₂) (by omega)
    have hR:R₁ = W ++ R₂ := by
      apply List.append_cancel_left (as := V)
      simpa only [← hW,List.append_assoc] using hmid
    exact ⟨P,V,W,hP.symm,hV.symm,hW.symm,hR⟩
  have z0T:∀ L₁ u₁ R₁ L₂ u₂ R₂:List (Fin m × Bool),
      Ar11 n j A L₁ u₁ R₁ → Ar11 n j A L₂ u₂ R₂ →
      L₁.length ≤ L.length → L.length + u.length ≤ L₁.length + u₁.length →
      L₂.length ≤ L.length → L.length + u.length ≤ L₂.length + u₂.length →
      L₁.length ≤ L₂.length → L₁ = L₂ ∧ u₁ = u₂ ∧ R₁ = R₂ := by
    intro L₁ u₁ R₁ L₂ u₂ R₂ hmax₁ hmax₂ hleft₁ hright₁ hleft₂ hright₂ qB
    by_cases hend:L₂.length + u₂.length ≤ L₁.length + u₁.length
    · exact hmax₁.eq_of_interval_containment A L₁ u₁ R₁ L₂ u₂ R₂ hmax₂ qB hend
    · have hw₁ := ((bl850 n j A L₁ u₁ R₁).mp hmax₁).2.1
      have hw₂ := ((bl850 n j A L₂ u₂ R₂).mp hmax₂).2.1
      obtain ⟨P,V,W,hL₂,hu₁,hu₂,hR₁⟩ := jw L₁ u₁ R₁ L₂ u₂ R₂
        hw₁ hw₂ qB (by omega) (by omega)
      have tJ:A.toWord = L₂ ++ V ++ (W ++ R₂) := by
        rw [hw₂,hu₂]
        simp only [List.append_assoc]
      have zjz := congrArg List.length hL₂
      have zDN := congrArg List.length hu₁
      simp only [List.length_append] at zjz zDN
      have hsub:u <:+: V := zqO L u R L₂ V (W ++ R₂) ZH tJ hleft₂ (by omega)
      have zDM:A.toWord = L₁ ++ (P ++ V ++ W) ++ R₂ := by
        rw [hw₁,hu₁,hR₁]
        simp only [List.append_assoc]
      have hm₁:Ar11 n j A L₁ (P ++ V) R₁ := by
        simpa only [hu₁] using hmax₁
      have hm₂:Ar11 n j A (L₁ ++ P) (V ++ W) R₂ := by
        simpa only [hL₂,hu₂] using hmax₂
      have heq := hm₁.eq_of_long_overlap_decomposition m n hm hn zF j zP
        A L₁ P V W R₁ R₂ hm₂ zDM a ha u K hu qQ hsub
      simpa only [hL₂,hu₁,hu₂] using heq
  by_cases qB:L₁.length ≤ L₂.length
  · exact z0T L₁ u₁ R₁ L₂ u₂ R₂ hmax₁ hmax₂ hleft₁ hright₁ hleft₂ hright₂ qB
  · obtain ⟨hL,hu,hR⟩ := z0T L₂ u₂ R₂ L₁ u₁ R₁ hmax₂ hmax₁
      hleft₂ hright₂ hleft₁ hright₁ (by omega)
    exact ⟨hL.symm,hu.symm,hR.symm⟩
end ART
namespace ART
theorem bl907 {α:Type*} (w L u R:List α)
    (h:w = L ++ u ++ R) :
    (w.take L.length,(w.drop L.length).take u.length,w.drop (L.length + u.length)) =
      (L,u,R) := by
  simp only [h,List.append_assoc,List.take_left,← List.drop_drop,List.drop_left]
theorem bl908 {α:Type*} (w:List α) :
    {t:List α × List α × List α | w = t.1 ++ t.2.1 ++ t.2.2} =
      Set.range (fun ij:Fin (w.length + 1) × Fin (w.length + 1) =>
        (w.take ij.1,(w.drop ij.1).take ij.2,w.drop (ij.1 + ij.2))) := by
  ext t
  constructor
  · intro h
    rcases t with ⟨L,u,R⟩
    have hlen := congrArg List.length h
    simp only [List.length_append] at hlen
    refine ⟨(⟨L.length,by omega⟩,⟨u.length,by omega⟩),?_⟩
    exact bl907 w L u R h
  · rintro ⟨⟨i,j⟩,rfl⟩
    change w = w.take i ++ (w.drop i).take j ++ w.drop (i + j)
    rw [← List.drop_drop (i := (j:ℕ)) (j := (i:ℕ)),List.append_assoc,
      List.take_append_drop,List.take_append_drop]
theorem bl746 {α:Type*} (w:List α) :
    Set.Finite {t:List α × List α × List α | w = t.1 ++ t.2.1 ++ t.2.2} := by
  rw [bl908]
  exact Set.finite_range _
theorem bl748 {m:ℕ} (n r:ℕ) (A:FreeGroup (Fin m)) :
    Set.Finite {t:List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool) |
      Ar11 n r A t.1 t.2.1 t.2.2} := by
  apply (bl746 A.toWord).subset
  intro t ht
  exact ((bl850 n r A t.1 t.2.1 t.2.2).mp ht).2.1
theorem bl927 {m:ℕ} (n r:ℕ) (A:FreeGroup (Fin m)) :
    Set.InjOn
      (fun t:List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool) => t.1.length)
      {t | Ar11 n r A t.1 t.2.1 t.2.2} := by
  intro x hx y hy qB
  dsimp only at qB
  by_cases Qu:y.2.1.length ≤ x.2.1.length
  · have h := hx.eq_of_interval_containment A x.1 x.2.1 x.2.2 y.1 y.2.1 y.2.2 hy
      (by omega) (by omega)
    exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2)
  · have h := hy.eq_of_interval_containment A y.1 y.2.1 y.2.2 x.1 x.2.1 x.2.2 hx
      (by omega) (by omega)
    exact (Prod.ext h.1 (Prod.ext h.2.1 h.2.2)).symm
theorem bl747 {m:ℕ} (n r:ℕ)
    (hn:16 ≤ n) (hr:0 < r) (A:FreeGroup (Fin m)) :
    Set.Finite {p :
      (List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)) ×
        FreeGroup (Fin m) |
      A.toWord = p.1.1 ++ p.1.2.1 ++ p.1.2.2 ∧ p.2 ^ n ∈ rankRels n r ∧
        ∃ K:ℕ,p.1.2.1 <+: (List.replicate K p.2.toWord).flatten ∧
          16 * p.2.toWord.length ≤ p.1.2.1.length} := by
  apply Set.Finite.of_finite_image (f := Prod.fst)
  · apply (bl746 A.toWord).subset
    intro t ht
    obtain ⟨p,hp,rfl⟩ := ht
    exact hp.1
  · intro x hx y hy hxy
    rcases x with ⟨t,a⟩
    rcases y with ⟨v,b⟩
    dsimp only at hxy
    subst v
    obtain ⟨_,ha,K,hua,qQ⟩ := hx
    obtain ⟨_,hb,M,hub,_⟩ := hy
    have hab := bl198 n r hn hr a b ha hb t.2.1 K M hua hub qQ
    exact Prod.ext rfl hab
theorem bl749 {m:ℕ} (n r:ℕ)
    (hn:16 ≤ n) (hr:0 < r) (A:FreeGroup (Fin m)) :
    Set.Finite {p :
      (List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)) ×
        FreeGroup (Fin m) |
      Ar11 n r A p.1.1 p.1.2.1 p.1.2.2 ∧ p.2 ^ n ∈ rankRels n r ∧
        ∃ K:ℕ,p.1.2.1 <+: (List.replicate K p.2.toWord).flatten ∧
          16 * p.2.toWord.length ≤ p.1.2.1.length} := by
  apply (bl747 n r hn hr A).subset
  intro p hp
  exact ⟨((bl850 n r A p.1.1 p.1.2.1 p.1.2.2).mp hp.1).2.1,hp.2⟩
theorem bl750 {m:ℕ} (n r:ℕ)
    (hn:16 ≤ n) (hr:0 < r) (A:FreeGroup (Fin m)) (q:ℚ) (hq:16 ≤ q) :
    Set.Finite {p :
      (List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)) ×
        FreeGroup (Fin m) |
      Ar11 n r A p.1.1 p.1.2.1 p.1.2.2 ∧ p.2 ^ n ∈ rankRels n r ∧
        ∃ K:ℕ,p.1.2.1 <+: (List.replicate K p.2.toWord).flatten ∧
          q * (p.2.toWord.length:ℚ) ≤ (p.1.2.1.length:ℚ)} := by
  apply (bl749 n r hn hr A).subset
  intro p hp
  obtain ⟨hmax,hrel,K,Z4,qZ⟩ := hp
  refine ⟨hmax,hrel,K,Z4,?_⟩
  have h16:(16:ℚ) * (p.2.toWord.length:ℚ) ≤ (p.1.2.1.length:ℚ) :=
    (mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg _)).trans qZ
  exact_mod_cast h16
end ART
namespace ART
open scoped symmDiff
private noncomputable def Ar109:ℕ → Bool :=
  StageRaw.Ar89
private noncomputable def Ar17 {m:ℕ} (n s:ℕ)
    (A B:FreeGroup (Fin m)):Prop :=
  StageRaw.winnerOutput m n s (StageRaw.input n s) A B
private structure Ar76 (m n s:ℕ)
    (output:FreeGroup (Fin m) → FreeGroup (Fin m) → Prop):Prop where
  pf_exists_output:∀ A ∈ canonicalWords (m := m) n (s - 1),
    ¬Ar5 n s ((n:ℚ) - 123) A → ∃ B,output A B
  pf_output_properties:∀ A B,A ∈ canonicalWords (m := m) n (s - 1) →
    ¬Ar5 n s ((n:ℚ) - 123) A → output A B →
      B ∈ canonicalWords n (s - 1) ∧
      ¬Ar5 n s ((n:ℚ) / 2 + 46) B ∧
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ s,rankRels n i)) B =
        QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ s,rankRels n i)) A
  pf_unchanged_small:∀ A ∈ canonicalWords (m := m) n (s - 1),
    ¬Ar5 n s ((n:ℚ) / 2 - 5 * 15 - 2) A → output A A
  pf_inv:∀ A B,A ∈ canonicalWords (m := m) n (s - 1) →
    ¬Ar5 n s ((n:ℚ) - 123) A → output A B → output A⁻¹ B⁻¹
theorem Ar76.exists_output:type_of% @Ar76.pf_exists_output := @Ar76.pf_exists_output
theorem Ar76.output_properties:type_of% @Ar76.pf_output_properties := @Ar76.pf_output_properties
theorem Ar76.unchanged_small:type_of% @Ar76.pf_unchanged_small := @Ar76.pf_unchanged_small
theorem Ar76.inv:type_of% @Ar76.pf_inv := @Ar76.pf_inv
theorem Ar76.build:type_of% @Ar76.mk := @Ar76.mk
private structure Ar70 (m N M K:ℕ)
    (zX:Finset (Fin N) → FreeGroup (Fin m))
    (Zm:Finset (Fin M) → FreeGroup (Fin m))
    (zj:Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (zG:Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (zD:Finset (Fin N) → Fin N → FreeGroup (Fin m))
    (zQ:Finset (Fin M) → Fin M → FreeGroup (Fin m))
    (zH:Fin N → ℕ) (zY:Fin M → ℕ)
    (cost:Fin N → Bool → Bool → Bool → ℚ)
    (Zd:Fin M → Bool → Bool → Bool → ℚ)
    (z5:Fin K → Fin N) (z6:Fin K → Fin M)
    (ZS:Finset (Fin M)):Prop where
  pf_old_order:StrictMono z5
  pf_new_order:StrictMono z6
  pf_base_face:ZS = ∅ ∨ ∃ j:Fin K,ZS = {z6 j}
  pf_corner_words:∀ T:Finset (Fin K),
    zX (T.image z5) = Zm (ZS ∆ T.image z6)
  pf_marks:∀ (T:Finset (Fin K)) (j:Fin K),
    zj (T.image z5) (z5 j) =
      zG (ZS ∆ T.image z6) (z6 j)
  pf_roots:∀ (T:Finset (Fin K)) (j:Fin K),
    zD (T.image z5) (z5 j) =
      zQ (ZS ∆ T.image z6) (z6 j)
  pf_periods:∀ j,zH (z5 j) = zY (z6 j)
  pf_old_marginal:∀ i:Fin N,(∀ j,z5 j ≠ i) →
    ∃ l q:Bool,cost i l false q < 78
  pf_new_marginal:∀ i:Fin M,(∀ j,z6 j ≠ i) →
    ∃ l q:Bool,Zd i l false q < 78
theorem Ar70.old_order:type_of% @Ar70.pf_old_order := @Ar70.pf_old_order
theorem Ar70.new_order:type_of% @Ar70.pf_new_order := @Ar70.pf_new_order
theorem Ar70.base_face:type_of% @Ar70.pf_base_face := @Ar70.pf_base_face
theorem Ar70.corner_words:type_of% @Ar70.pf_corner_words := @Ar70.pf_corner_words
theorem Ar70.marks:type_of% @Ar70.pf_marks := @Ar70.pf_marks
theorem Ar70.roots:type_of% @Ar70.pf_roots := @Ar70.pf_roots
theorem Ar70.periods:type_of% @Ar70.pf_periods := @Ar70.pf_periods
theorem Ar70.old_marginal:type_of% @Ar70.pf_old_marginal := @Ar70.pf_old_marginal
theorem Ar70.new_marginal:type_of% @Ar70.pf_new_marginal := @Ar70.pf_new_marginal
theorem Ar70.build:type_of% @Ar70.mk := @Ar70.mk
private def Ar16 {m:ℕ} (n r:ℕ) (μ:ℚ)
    (A B:FreeGroup (Fin m)):Prop :=
    A ∈ canonicalWords n (r - 1) ∧
        ∃ L u R:List (Fin m × Bool),∃ a:FreeGroup (Fin m),∃ K:ℕ,
          Ar11 n r A L u R ∧ a ^ n ∈ rankRels n r ∧
          u <+: (List.replicate K a.toWord).flatten ∧
          μ * (a.toWord.length:ℚ) ≤ (u.length:ℚ) ∧
          B = Ar108 n (r - 1)
            (FreeGroup.mk L * (a ^ n)⁻¹ * FreeGroup.mk u * FreeGroup.mk R)
private def Ar18 {m:ℕ} (n r:ℕ)
    (A B:FreeGroup (Fin m)):Prop :=
  let P := fun X:FreeGroup (Fin m) => X ∈ canonicalWords n (r - 1) ∧
    ¬Ar5 n r ((n:ℚ) / 2 + 6 * 15 + 2) X
  P A ∧ P B ∧
    Relation.ReflTransGen (fun X Y => P X ∧ P Y ∧ Ar16 n r 15 X Y) A B
private structure Ar80 (m n s N:ℕ)
    (zH:Fin N → ℕ)
    (zX:Finset (Fin N) → FreeGroup (Fin m))
    (zA zj:Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (zE zD:Finset (Fin N) → Fin N → FreeGroup (Fin m))
    (zO:Finset (Fin N) → Fin N → List (Fin m × Bool))
    (Zw:Fin N → Bool → Finset (Fin N)) (j:Fin N)
    (qP Qd qC qw middle:List (Fin m × Bool))
    (cycles Iu Iv Fu Fv:ℕ) (shifted:FreeGroup (Fin m))
    (u₀ v₀ c d:List (Fin m × Bool))
    (p d₁ d₂ d₃ e:FreeGroup (Fin m)) (tail:List (Fin m × Bool)):Prop where
  pf_geometry :
      Ar36 m n s (zA (Zw j true) j).1
        ((zE (Zw j true) j ^ n)⁻¹ * FreeGroup.mk (zA (Zw j true) j).2.1).toWord
        (zX (insert j (Zw j true))) p d₁ d₂ d₃ e (zD (insert j (Zw j true)) j) middle tail
        (zj (insert j (Zw j true)) j) (zH j) ∧
      qP = d₂.toWord ∧ Qd = e.toWord ∧
      (zj (insert j (Zw j true)) j).1 ++ qC = p.toWord ++ d₃.toWord ∧
      ((zE (Zw j true) j ^ n)⁻¹ * FreeGroup.mk (zA (Zw j true) j).2.1).toWord =
        qP ++ middle ++ Qd ∧
      (zj (insert j (Zw j true)) j).2.1 = qC ++ middle ++ qw ∧
      16 * zH j ≤ middle.length ∧
      qP.length < 15 * zH j ∧ Qd.length < 15 * zH j ∧
      qC.length < 15 * zH j ∧ qw.length < 15 * zH j ∧
      Iu + (zO (Zw j false) j).length = cycles * (zE (Zw j true) j ^ n).toWord.length +
        (zO (Zw j true) j).length ∧
      Iv + qP.length = cycles * (zE (Zw j true) j ^ n).toWord.length +
        qC.length ∧
      Ar78 m n s (zE (Zw j true) j) shifted
        (zj (Zw j false) j).2.1 (zj (insert j (Zw j true)) j).2.1 Iu Iv Fu Fv u₀ v₀ c d
theorem Ar80.geometry:type_of% @Ar80.pf_geometry := @Ar80.pf_geometry
theorem Ar80.build:type_of% @Ar80.mk := @Ar80.mk
private structure Ar46 {ι:Type*} [LinearOrder ι]
    (m n r:ℕ) (zX:Finset ι → FreeGroup (Fin m))
    (occ:Finset ι → ι →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (roots:Finset ι → ι → FreeGroup (Fin m)):Prop where
  pf_maximal:∀ T j,j ∉ T →
    Ar11 n r (zX T) (occ T j).1 (occ T j).2.1 (occ T j).2.2
  pf_relator:∀ T j,j ∉ T → roots T j ^ n ∈ rankRels n r
  pf_fractional:∀ T j,j ∉ T →
    ∃ K:ℕ,(occ T j).2.1 <+: (List.replicate K (roots T j).toWord).flatten
  pf_long:∀ T j,j ∉ T → 16 * (roots T j).toWord.length ≤ (occ T j).2.1.length
  pf_output:∀ T i,i ∉ T → zX (insert i T) = Ar108 n (r - 1)
    (FreeGroup.mk (occ T i).1 * (roots T i ^ n)⁻¹ *
      FreeGroup.mk (occ T i).2.1 * FreeGroup.mk (occ T i).2.2)
  pf_before:∀ T i j,i ∉ T → j ∉ insert i T → j < i → (occ (insert i T) j).1 = (occ T j).1
  pf_after:∀ T i j,i ∉ T → j ∉ insert i T → i < j → (occ (insert i T) j).2.2 = (occ T j).2.2
theorem Ar46.maximal:type_of% @Ar46.pf_maximal := @Ar46.pf_maximal
theorem Ar46.relator:type_of% @Ar46.pf_relator := @Ar46.pf_relator
theorem Ar46.fractional:type_of% @Ar46.pf_fractional := @Ar46.pf_fractional
theorem Ar46.long:type_of% @Ar46.pf_long := @Ar46.pf_long
theorem Ar46.output:type_of% @Ar46.pf_output := @Ar46.pf_output
theorem Ar46.before:type_of% @Ar46.pf_before := @Ar46.pf_before
theorem Ar46.after:type_of% @Ar46.pf_after := @Ar46.pf_after
theorem Ar46.build:type_of% @Ar46.mk := @Ar46.mk
private structure Ar45 (m n r:ℕ)
    (A B:FreeGroup (Fin m))
    (original observer:List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (a b:FreeGroup (Fin m)):Prop where
  pf_source_canonical:A ∈ canonicalWords n (r - 1)
  pf_target_canonical:B ∈ canonicalWords n (r - 1)
  pf_original_maximal:Ar11 n r A original.1 original.2.1 original.2.2
  pf_original_relator:a ^ n ∈ rankRels n r
  pf_original_fractional:∃ K:ℕ,original.2.1 <+: (List.replicate K a.toWord).flatten
  pf_original_lower:16 * a.toWord.length ≤ original.2.1.length
  pf_original_upper:original.2.1.length ≤ (n - 46) * a.toWord.length
  pf_observer_maximal:Ar11 n r B observer.1 observer.2.1 observer.2.2
  pf_observer_relator:b ^ n ∈ rankRels n r
  pf_observer_fractional:∃ K:ℕ,observer.2.1 <+: (List.replicate K b.toWord).flatten
  pf_period_length:b.toWord.length = a.toWord.length
  pf_observer_lower:16 * a.toWord.length ≤ observer.2.1.length
  pf_forward:B = Ar108 n (r - 1)
    (FreeGroup.mk original.1 * (a ^ n)⁻¹ * FreeGroup.mk original.2.1 * FreeGroup.mk original.2.2)
  pf_backward:A = Ar108 n (r - 1)
    (FreeGroup.mk observer.1 * (b ^ n)⁻¹ * FreeGroup.mk observer.2.1 * FreeGroup.mk observer.2.2)
  pf_diagram:∃ p d₁ d₂ d₃ e:FreeGroup (Fin m),∃ middle tail:List (Fin m × Bool),
    Ar36 m n r original.1
      ((a ^ n)⁻¹ * FreeGroup.mk original.2.1).toWord B p d₁ d₂ d₃ e b middle tail
      observer a.toWord.length
theorem Ar45.source_canonical:type_of% @Ar45.pf_source_canonical := @Ar45.pf_source_canonical
theorem Ar45.target_canonical:type_of% @Ar45.pf_target_canonical := @Ar45.pf_target_canonical
theorem Ar45.original_maximal:type_of% @Ar45.pf_original_maximal := @Ar45.pf_original_maximal
theorem Ar45.original_relator:type_of% @Ar45.pf_original_relator := @Ar45.pf_original_relator
theorem Ar45.original_fractional:type_of% @Ar45.pf_original_fractional := @Ar45.pf_original_fractional
theorem Ar45.original_lower:type_of% @Ar45.pf_original_lower := @Ar45.pf_original_lower
theorem Ar45.original_upper:type_of% @Ar45.pf_original_upper := @Ar45.pf_original_upper
theorem Ar45.observer_maximal:type_of% @Ar45.pf_observer_maximal := @Ar45.pf_observer_maximal
theorem Ar45.observer_relator:type_of% @Ar45.pf_observer_relator := @Ar45.pf_observer_relator
theorem Ar45.observer_fractional:type_of% @Ar45.pf_observer_fractional := @Ar45.pf_observer_fractional
theorem Ar45.period_length:type_of% @Ar45.pf_period_length := @Ar45.pf_period_length
theorem Ar45.observer_lower:type_of% @Ar45.pf_observer_lower := @Ar45.pf_observer_lower
theorem Ar45.forward:type_of% @Ar45.pf_forward := @Ar45.pf_forward
theorem Ar45.backward:type_of% @Ar45.pf_backward := @Ar45.pf_backward
theorem Ar45.diagram:type_of% @Ar45.pf_diagram := @Ar45.pf_diagram
theorem Ar45.build:type_of% @Ar45.mk := @Ar45.mk
private structure Ar81 (m n r:ℕ) (θ κ:ℚ)
    (A:FreeGroup (Fin m)) (P X v Y S M z T:List (Fin m × Bool))
    (a b:FreeGroup (Fin m)):Prop where
  pf_canonical:A ∈ canonicalWords n (r - 1)
  pf_bounded:¬Ar5 n r (κ + 31) A
  pf_word:A.toWord = P ++ X ++ v ++ Y ++ S
  pf_tail_bounded:¬Ar5 n r κ (FreeGroup.mk S)
  pf_seed_relator:a ^ n ∈ rankRels n r
  pf_seed_fractional:∃ K:ℕ,v <+: (List.replicate K a.toWord).flatten
  pf_seed_long:16 * a.toWord.length ≤ v.length
  pf_maximal:Ar11 n r A M z T
  pf_relator:b ^ n ∈ rankRels n r
  pf_fractional:∃ I:ℕ,z <+: (List.replicate I b.toWord).flatten
  pf_long:47 * b.toWord.length ≤ z.length
  pf_short:(z.length:ℚ) ≤ θ * b.toWord.length
  pf_seed_start:M.length ≤ P.length + X.length
  pf_seed_end:P.length + X.length + v.length ≤ M.length + z.length
  pf_passed:¬Ar5 n r (θ + 31) (FreeGroup.mk (M ++ z))
  pf_left_free:∀ d:FreeGroup (Fin m),d ^ n ∈ rankRels n r →
    ¬(List.replicate 15 d.toWord).flatten <:+: X
  pf_right_free:∀ d:FreeGroup (Fin m),d ^ n ∈ rankRels n r →
    ¬(List.replicate 15 d.toWord).flatten <:+: Y
theorem Ar81.canonical:type_of% @Ar81.pf_canonical := @Ar81.pf_canonical
theorem Ar81.bounded:type_of% @Ar81.pf_bounded := @Ar81.pf_bounded
theorem Ar81.word:type_of% @Ar81.pf_word := @Ar81.pf_word
theorem Ar81.tail_bounded:type_of% @Ar81.pf_tail_bounded := @Ar81.pf_tail_bounded
theorem Ar81.seed_relator:type_of% @Ar81.pf_seed_relator := @Ar81.pf_seed_relator
theorem Ar81.seed_fractional:type_of% @Ar81.pf_seed_fractional := @Ar81.pf_seed_fractional
theorem Ar81.seed_long:type_of% @Ar81.pf_seed_long := @Ar81.pf_seed_long
theorem Ar81.maximal:type_of% @Ar81.pf_maximal := @Ar81.pf_maximal
theorem Ar81.relator:type_of% @Ar81.pf_relator := @Ar81.pf_relator
theorem Ar81.fractional:type_of% @Ar81.pf_fractional := @Ar81.pf_fractional
theorem Ar81.long:type_of% @Ar81.pf_long := @Ar81.pf_long
theorem Ar81.short:type_of% @Ar81.pf_short := @Ar81.pf_short
theorem Ar81.seed_start:type_of% @Ar81.pf_seed_start := @Ar81.pf_seed_start
theorem Ar81.seed_end:type_of% @Ar81.pf_seed_end := @Ar81.pf_seed_end
theorem Ar81.passed:type_of% @Ar81.pf_passed := @Ar81.pf_passed
theorem Ar81.left_free:type_of% @Ar81.pf_left_free := @Ar81.pf_left_free
theorem Ar81.right_free:type_of% @Ar81.pf_right_free := @Ar81.pf_right_free
theorem Ar81.build:type_of% @Ar81.mk := @Ar81.mk
private structure Ar65 (m n:ℕ) (Q:FreeGroup (Fin m))
    (D z E:List (Fin m × Bool)):Prop where
  pf_word:Q.toWord = D ++ z ++ E
  pf_left:∃ c d:Fin m × Bool,∃ K L:ℕ,
    D = List.replicate K c ++ List.replicate L d
  pf_right:∃ c d:Fin m × Bool,∃ K L:ℕ,
    E = List.replicate K c ++ List.replicate L d
  pf_periodic:z = [] ∨ ∃ b:FreeGroup (Fin m),∃ K:ℕ,
    b ^ n ∈ rankRels n 2 ∧ z <+: (List.replicate K b.toWord).flatten
theorem Ar65.word:type_of% @Ar65.pf_word := @Ar65.pf_word
theorem Ar65.left:type_of% @Ar65.pf_left := @Ar65.pf_left
theorem Ar65.right:type_of% @Ar65.pf_right := @Ar65.pf_right
theorem Ar65.periodic:type_of% @Ar65.pf_periodic := @Ar65.pf_periodic
theorem Ar65.build:type_of% @Ar65.mk := @Ar65.mk
private structure Ar56 (m n s:ℕ) (threshold:ℚ)
    (H C P Q R P' Q' R':FreeGroup (Fin m)):Prop where
  pf_canonical:H ∈ canonicalWords n (s - 1)
  pf_source:H.toWord = P.toWord ++ Q.toWord ++ R.toWord
  pf_output:C.toWord = P'.toWord ++ Q'.toWord ++ R'.toWord
  pf_retained_prefix:P'.toWord <+: P.toWord
  pf_suffix:R'.toWord <:+ R.toWord
  pf_prefix_strict:P'.toWord.length < P.toWord.length
  pf_suffix_strict:R'.toWord.length < R.toWord.length
  pf_rank_two_middle:s = 2 → ∃ D z E,
    Ar65 m n Q' D z E
  pf_witness:∃ L₀ u R₀ x y:List (Fin m × Bool),∃ a:FreeGroup (Fin m),∃ K:ℕ,
    Ar11 n s H L₀ u R₀ ∧ a ^ n ∈ rankRels n s ∧
    u <+: (List.replicate K a.toWord).flatten ∧
    threshold * a.toWord.length < (u.length:ℚ) ∧
    C = Ar108 n (s - 1)
      (FreeGroup.mk L₀ * (a ^ n)⁻¹ * FreeGroup.mk u * FreeGroup.mk R₀) ∧
    P.toWord = L₀ ++ x ∧ R.toWord = y ++ R₀ ∧ u = x ++ Q.toWord ++ y ∧
    x ≠ [] ∧ y ≠ [] ∧
    ((u = (List.replicate n a.toWord).flatten ++
          ((a ^ n)⁻¹ * FreeGroup.mk u).toWord ∧
        P'.toWord = L₀ ∧ R'.toWord = R₀ ∧
        Q'.toWord = ((a ^ n)⁻¹ * FreeGroup.mk u).toWord) ∨
      (((a ^ n)⁻¹ * FreeGroup.mk u).toWord.length < 30 * a.toWord.length ∧
        ∃ D E:FreeGroup (Fin m),
          Q'.toWord = D.toWord ++ E.toWord ∧
          Ar12 n (s - 1) 15 D ∧ Ar12 n (s - 1) 15 E ∧
            ((∀ b:FreeGroup (Fin m),b ^ n ∈ rankRels n s →
              ¬(List.replicate 15 b.toWord).flatten <:+: Q'.toWord) ∨
            (∃ d:FreeGroup (Fin m),Ar12 n (s - 1) 15 d ∧
              L₀ = P'.toWord ++ d.toWord) ∨
            (∃ e:FreeGroup (Fin m),Ar12 n (s - 1) 15 e ∧
              R₀ = e.toWord ++ R'.toWord))) ∨
      (∃ d₁ d₂ d₃ e₁ e₂ e₃:FreeGroup (Fin m),∃ middle:List (Fin m × Bool),
        Ar7 n (s - 1) d₁ d₂ d₃ ∧
        Ar7 n (s - 1) e₁ e₂ e₃ ∧ middle ≠ [] ∧
        L₀ = P'.toWord ++ d₁.toWord ∧ R₀ = e₂.toWord ++ R'.toWord ∧
        ((a ^ n)⁻¹ * FreeGroup.mk u).toWord = d₂.toWord ++ middle ++ e₁.toWord ∧
        Q'.toWord = d₃.toWord ++ middle ++ e₃.toWord))
theorem Ar56.canonical:type_of% @Ar56.pf_canonical := @Ar56.pf_canonical
theorem Ar56.source:type_of% @Ar56.pf_source := @Ar56.pf_source
theorem Ar56.output:type_of% @Ar56.pf_output := @Ar56.pf_output
theorem Ar56.retained_prefix:type_of% @Ar56.pf_retained_prefix := @Ar56.pf_retained_prefix
theorem Ar56.suffix:type_of% @Ar56.pf_suffix := @Ar56.pf_suffix
theorem Ar56.prefix_strict:type_of% @Ar56.pf_prefix_strict := @Ar56.pf_prefix_strict
theorem Ar56.suffix_strict:type_of% @Ar56.pf_suffix_strict := @Ar56.pf_suffix_strict
theorem Ar56.rank_two_middle:type_of% @Ar56.pf_rank_two_middle := @Ar56.pf_rank_two_middle
theorem Ar56.witness:type_of% @Ar56.pf_witness := @Ar56.pf_witness
theorem Ar56.build:type_of% @Ar56.mk := @Ar56.mk
private structure Ar53 (m n s:ℕ) (κ:ℚ)
    (A B p₀ q₀ X C L Q R U V:FreeGroup (Fin m)):Prop where
  pf_old_triangle:∃ e₁ e₂ e₃:FreeGroup (Fin m),
    Ar85 n (s - 1) A B p₀ q₀ X e₁ e₂ e₃
  pf_canonical:C ∈ canonicalWords n (s - 1)
  pf_bounded:¬Ar5 n s (κ + 46) C
  pf_coset:QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ s,rankRels n i)) C =
    QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ s,rankRels n i)) (A * B)
  pf_word:C.toWord = L.toWord ++ Q.toWord ++ R.toWord
  pf_left:A.toWord = L.toWord ++ U.toWord ++ X.toWord
  pf_right:B.toWord = X⁻¹.toWord ++ V.toWord ++ R.toWord
  pf_reduced:FreeGroup.IsReduced (L.toWord ++ U.toWord ++ V.toWord ++ R.toWord)
  pf_retained_prefix:L.toWord <+: p₀.toWord
  pf_suffix:R.toWord <:+ q₀.toWord
  pf_middle:∃ D E:FreeGroup (Fin m),∃ z:List (Fin m × Bool),
    Q.toWord = D.toWord ++ z ++ E.toWord ∧
    (∀ b:FreeGroup (Fin m),b ^ n ∈ rankRels n s →
      ¬(List.replicate 15 b.toWord).flatten <:+: D.toWord) ∧
    (∀ b:FreeGroup (Fin m),b ^ n ∈ rankRels n s →
      ¬(List.replicate 15 b.toWord).flatten <:+: E.toWord) ∧
    (z = [] ∨ ∃ b:FreeGroup (Fin m),∃ K:ℕ,
      b ^ n ∈ rankRels n s ∧ z <+: (List.replicate K b.toWord).flatten)
  pf_trace:Relation.ReflTransGen (Ar16 n s (κ + 46))
    (Ar108 n (s - 1) (A * B)) C
  pf_aligned:L = p₀ → R = q₀ → C = Ar108 n (s - 1) (A * B)
  pf_selected_run:∃ N:ℕ,∃ H P M S:ℕ → FreeGroup (Fin m),
    H 0 = Ar108 n (s - 1) (A * B) ∧ P 0 = p₀ ∧ S 0 = q₀ ∧
    H N = C ∧ P N = L ∧ M N = Q ∧ S N = R ∧
    (∀ k,k ≤ N →
      H k ∈ canonicalWords n (s - 1) ∧
      (H k).toWord = (P k).toWord ++ (M k).toWord ++ (S k).toWord ∧
      (P k).toWord <+: p₀.toWord ∧ (S k).toWord <:+ q₀.toWord ∧
      ∃ D E:FreeGroup (Fin m),∃ z:List (Fin m × Bool),
        (M k).toWord = D.toWord ++ z ++ E.toWord ∧
        (∀ b:FreeGroup (Fin m),b ^ n ∈ rankRels n s →
          ¬(List.replicate 15 b.toWord).flatten <:+: D.toWord) ∧
        (∀ b:FreeGroup (Fin m),b ^ n ∈ rankRels n s →
          ¬(List.replicate 15 b.toWord).flatten <:+: E.toWord) ∧
        (z = [] ∨ ∃ b:FreeGroup (Fin m),∃ K:ℕ,
          b ^ n ∈ rankRels n s ∧ z <+: (List.replicate K b.toWord).flatten)) ∧
    (∀ k,k < N → ∀ b:FreeGroup (Fin m),b ^ n ∈ rankRels n s →
      ¬(List.replicate 46 b.toWord).flatten <:+: (M k).toWord) ∧
    (∀ k,k < N → Ar56 m n s
      (if k + 1 < N then (n:ℚ) - 46 else κ + 46)
      (H k) (H (k + 1)) (P k) (M k) (S k) (P (k + 1)) (M (k + 1)) (S (k + 1)))
theorem Ar53.old_triangle:type_of% @Ar53.pf_old_triangle := @Ar53.pf_old_triangle
theorem Ar53.canonical:type_of% @Ar53.pf_canonical := @Ar53.pf_canonical
theorem Ar53.bounded:type_of% @Ar53.pf_bounded := @Ar53.pf_bounded
theorem Ar53.coset:type_of% @Ar53.pf_coset := @Ar53.pf_coset
theorem Ar53.word:type_of% @Ar53.pf_word := @Ar53.pf_word
theorem Ar53.left:type_of% @Ar53.pf_left := @Ar53.pf_left
theorem Ar53.right:type_of% @Ar53.pf_right := @Ar53.pf_right
theorem Ar53.reduced:type_of% @Ar53.pf_reduced := @Ar53.pf_reduced
theorem Ar53.retained_prefix:type_of% @Ar53.pf_retained_prefix := @Ar53.pf_retained_prefix
theorem Ar53.suffix:type_of% @Ar53.pf_suffix := @Ar53.pf_suffix
theorem Ar53.middle:type_of% @Ar53.pf_middle := @Ar53.pf_middle
theorem Ar53.trace:type_of% @Ar53.pf_trace := @Ar53.pf_trace
theorem Ar53.aligned:type_of% @Ar53.pf_aligned := @Ar53.pf_aligned
theorem Ar53.selected_run:type_of% @Ar53.pf_selected_run := @Ar53.pf_selected_run
theorem Ar53.build:type_of% @Ar53.mk := @Ar53.mk
private structure Ar55 (m n s:ℕ) (κ:ℚ)
    (A B p₀ q₀ X C L Q R U V:FreeGroup (Fin m)):Prop where
  pf_old_triangle:∃ e₁ e₂ e₃:FreeGroup (Fin m),
    Ar85 n (s - 1) A B p₀ q₀ X e₁ e₂ e₃
  pf_canonical:C ∈ canonicalWords n (s - 1)
  pf_coset:QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ s,rankRels n i)) C =
    QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ s,rankRels n i)) (A * B)
  pf_word:C.toWord = L.toWord ++ Q.toWord ++ R.toWord
  pf_left:A.toWord = L.toWord ++ U.toWord ++ X.toWord
  pf_right:B.toWord = X⁻¹.toWord ++ V.toWord ++ R.toWord
  pf_reduced:FreeGroup.IsReduced (L.toWord ++ U.toWord ++ V.toWord ++ R.toWord)
  pf_retained_prefix:L.toWord <+: p₀.toWord
  pf_suffix:R.toWord <:+ q₀.toWord
  pf_middle:∃ D E:FreeGroup (Fin m),∃ z:List (Fin m × Bool),
    Q.toWord = D.toWord ++ z ++ E.toWord ∧
    (∀ b:FreeGroup (Fin m),b ^ n ∈ rankRels n s →
      ¬(List.replicate 15 b.toWord).flatten <:+: D.toWord) ∧
    (∀ b:FreeGroup (Fin m),b ^ n ∈ rankRels n s →
      ¬(List.replicate 15 b.toWord).flatten <:+: E.toWord) ∧
    (z = [] ∨ ∃ b:FreeGroup (Fin m),∃ K:ℕ,
      b ^ n ∈ rankRels n s ∧ z <+: (List.replicate K b.toWord).flatten)
  pf_aligned:L = p₀ → R = q₀ → C = Ar108 n (s - 1) (A * B)
  pf_nonterminal_middle:Ar5 n s (κ + 46) C →
    ∀ b:FreeGroup (Fin m),b ^ n ∈ rankRels n s →
      ¬(List.replicate 46 b.toWord).flatten <:+: Q.toWord
theorem Ar55.old_triangle:type_of% @Ar55.pf_old_triangle := @Ar55.pf_old_triangle
theorem Ar55.canonical:type_of% @Ar55.pf_canonical := @Ar55.pf_canonical
theorem Ar55.coset:type_of% @Ar55.pf_coset := @Ar55.pf_coset
theorem Ar55.word:type_of% @Ar55.pf_word := @Ar55.pf_word
theorem Ar55.left:type_of% @Ar55.pf_left := @Ar55.pf_left
theorem Ar55.right:type_of% @Ar55.pf_right := @Ar55.pf_right
theorem Ar55.reduced:type_of% @Ar55.pf_reduced := @Ar55.pf_reduced
theorem Ar55.retained_prefix:type_of% @Ar55.pf_retained_prefix := @Ar55.pf_retained_prefix
theorem Ar55.suffix:type_of% @Ar55.pf_suffix := @Ar55.pf_suffix
theorem Ar55.middle:type_of% @Ar55.pf_middle := @Ar55.pf_middle
theorem Ar55.aligned:type_of% @Ar55.pf_aligned := @Ar55.pf_aligned
theorem Ar55.nonterminal_middle:type_of% @Ar55.pf_nonterminal_middle := @Ar55.pf_nonterminal_middle
theorem Ar55.build:type_of% @Ar55.mk := @Ar55.mk
private structure Ar58 (m n s:ℕ)
    (A B X C' P' Q' S' U' V':FreeGroup (Fin m))
    (L u R:List (Fin m × Bool)) (a:FreeGroup (Fin m)):Prop where
  pf_target:C' = Ar108 n (s - 1)
    (FreeGroup.mk L * (a ^ n)⁻¹ * FreeGroup.mk u * FreeGroup.mk R)
  pf_prefix_cut:P'.toWord <+: L
  pf_suffix_cut:S'.toWord <:+ u ++ R
  pf_suffix_length:S'.toWord.length < R.length + 30 * a.toWord.length
  pf_word:C'.toWord = P'.toWord ++ Q'.toWord ++ S'.toWord
  pf_left:A.toWord = P'.toWord ++ U'.toWord ++ X.toWord
  pf_right:B.toWord = X⁻¹.toWord ++ V'.toWord ++ S'.toWord
  pf_reduced:FreeGroup.IsReduced (P'.toWord ++ U'.toWord ++ V'.toWord ++ S'.toWord)
  pf_rank_two_middle:s = 2 → ∃ D z E,
    Ar65 m n Q' D z E
  pf_middle:∃ D E:FreeGroup (Fin m),∃ z:List (Fin m × Bool),
    Q'.toWord = D.toWord ++ z ++ E.toWord ∧
    (∀ b:FreeGroup (Fin m),b ^ n ∈ rankRels n s →
      ¬(List.replicate 15 b.toWord).flatten <:+: D.toWord) ∧
    (∀ b:FreeGroup (Fin m),b ^ n ∈ rankRels n s →
      ¬(List.replicate 15 b.toWord).flatten <:+: E.toWord) ∧
    (z = [] ∨ ∃ b:FreeGroup (Fin m),∃ K:ℕ,
      b ^ n ∈ rankRels n s ∧ z <+: (List.replicate K b.toWord).flatten)
  pf_geometry :
    (u = (List.replicate n a.toWord).flatten ++ ((a ^ n)⁻¹ * FreeGroup.mk u).toWord ∧
      P'.toWord = L ∧ S'.toWord = R ∧ Q'.toWord = ((a ^ n)⁻¹ * FreeGroup.mk u).toWord) ∨
    (((a ^ n)⁻¹ * FreeGroup.mk u).toWord.length < 30 * a.toWord.length ∧
      ∃ D E:FreeGroup (Fin m),Q'.toWord = D.toWord ++ E.toWord ∧
        Ar12 n (s - 1) 15 D ∧ Ar12 n (s - 1) 15 E ∧
          ((∀ b:FreeGroup (Fin m),b ^ n ∈ rankRels n s →
            ¬(List.replicate 15 b.toWord).flatten <:+: Q'.toWord) ∨
          (∃ d:FreeGroup (Fin m),Ar12 n (s - 1) 15 d ∧
            L = P'.toWord ++ d.toWord) ∨
          (∃ e:FreeGroup (Fin m),Ar12 n (s - 1) 15 e ∧
            R = e.toWord ++ S'.toWord))) ∨
    (∃ d₁ d₂ d₃ e₁ e₂ e₃:FreeGroup (Fin m),∃ middle:List (Fin m × Bool),
      Ar7 n (s - 1) d₁ d₂ d₃ ∧
      Ar7 n (s - 1) e₁ e₂ e₃ ∧ middle ≠ [] ∧
      L = P'.toWord ++ d₁.toWord ∧ R = e₂.toWord ++ S'.toWord ∧
      ((a ^ n)⁻¹ * FreeGroup.mk u).toWord = d₂.toWord ++ middle ++ e₁.toWord ∧
      Q'.toWord = d₃.toWord ++ middle ++ e₃.toWord)
theorem Ar58.target:type_of% @Ar58.pf_target := @Ar58.pf_target
theorem Ar58.prefix_cut:type_of% @Ar58.pf_prefix_cut := @Ar58.pf_prefix_cut
theorem Ar58.suffix_cut:type_of% @Ar58.pf_suffix_cut := @Ar58.pf_suffix_cut
theorem Ar58.suffix_length:type_of% @Ar58.pf_suffix_length := @Ar58.pf_suffix_length
theorem Ar58.word:type_of% @Ar58.pf_word := @Ar58.pf_word
theorem Ar58.left:type_of% @Ar58.pf_left := @Ar58.pf_left
theorem Ar58.right:type_of% @Ar58.pf_right := @Ar58.pf_right
theorem Ar58.reduced:type_of% @Ar58.pf_reduced := @Ar58.pf_reduced
theorem Ar58.rank_two_middle:type_of% @Ar58.pf_rank_two_middle := @Ar58.pf_rank_two_middle
theorem Ar58.middle:type_of% @Ar58.pf_middle := @Ar58.pf_middle
theorem Ar58.geometry:type_of% @Ar58.pf_geometry := @Ar58.pf_geometry
theorem Ar58.build:type_of% @Ar58.mk := @Ar58.mk
private structure Ar57 (m n s:ℕ) (κ:ℚ)
    (A B X C' P' Q' S' U' V':FreeGroup (Fin m))
    (L u R:List (Fin m × Bool)) (a:FreeGroup (Fin m)):Prop extends
      Ar58 m n s A B X C' P' Q' S' U' V' L u R a where
  pf_continuing:Ar5 n s (κ + 46) C' →
    ((n:ℚ) - 46) * a.toWord.length < (u.length:ℚ) ∧
      ∀ b:FreeGroup (Fin m),b ^ n ∈ rankRels n s →
        ¬(List.replicate 46 b.toWord).flatten <:+: Q'.toWord
theorem Ar57.asAr58:type_of% @Ar57.toAr58 := @Ar57.toAr58
theorem Ar57.continuing:type_of% @Ar57.pf_continuing := @Ar57.pf_continuing
theorem Ar57.build:type_of% @Ar57.mk := @Ar57.mk
private structure Ar47 (m n s:ℕ)
    (C' P' Q' S':FreeGroup (Fin m))
    (L u R:List (Fin m × Bool)) (a:FreeGroup (Fin m)):Prop where
  pf_target:C' = Ar108 n (s - 1)
    (FreeGroup.mk L * (a ^ n)⁻¹ * FreeGroup.mk u * FreeGroup.mk R)
  pf_prefix_cut:P'.toWord <+: L
  pf_suffix_cut:S'.toWord <:+ u ++ R
  pf_suffix_length:S'.toWord.length < R.length + 30 * a.toWord.length
  pf_word:C'.toWord = P'.toWord ++ Q'.toWord ++ S'.toWord
  pf_rank_two_middle:s = 2 → ∃ D z E,
    Ar65 m n Q' D z E
  pf_middle:∃ D E:FreeGroup (Fin m),∃ z:List (Fin m × Bool),
    Q'.toWord = D.toWord ++ z ++ E.toWord ∧
    (∀ b:FreeGroup (Fin m),b ^ n ∈ rankRels n s →
      ¬(List.replicate 15 b.toWord).flatten <:+: D.toWord) ∧
    (∀ b:FreeGroup (Fin m),b ^ n ∈ rankRels n s →
      ¬(List.replicate 15 b.toWord).flatten <:+: E.toWord) ∧
    (z = [] ∨ ∃ b:FreeGroup (Fin m),∃ K:ℕ,
      b ^ n ∈ rankRels n s ∧ z <+: (List.replicate K b.toWord).flatten)
  pf_geometry :
    (u = (List.replicate n a.toWord).flatten ++ ((a ^ n)⁻¹ * FreeGroup.mk u).toWord ∧
      P'.toWord = L ∧ S'.toWord = R ∧ Q'.toWord = ((a ^ n)⁻¹ * FreeGroup.mk u).toWord) ∨
    (((a ^ n)⁻¹ * FreeGroup.mk u).toWord.length < 30 * a.toWord.length ∧
      ∃ D E:FreeGroup (Fin m),Q'.toWord = D.toWord ++ E.toWord ∧
        Ar12 n (s - 1) 15 D ∧ Ar12 n (s - 1) 15 E ∧
          ((∀ b:FreeGroup (Fin m),b ^ n ∈ rankRels n s →
            ¬(List.replicate 15 b.toWord).flatten <:+: Q'.toWord) ∨
          (∃ d:FreeGroup (Fin m),Ar12 n (s - 1) 15 d ∧
            L = P'.toWord ++ d.toWord) ∨
          (∃ e:FreeGroup (Fin m),Ar12 n (s - 1) 15 e ∧
            R = e.toWord ++ S'.toWord))) ∨
    (∃ d₁ d₂ d₃ e₁ e₂ e₃:FreeGroup (Fin m),∃ middle:List (Fin m × Bool),
      Ar7 n (s - 1) d₁ d₂ d₃ ∧
      Ar7 n (s - 1) e₁ e₂ e₃ ∧ middle ≠ [] ∧
      L = P'.toWord ++ d₁.toWord ∧ R = e₂.toWord ++ S'.toWord ∧
      ((a ^ n)⁻¹ * FreeGroup.mk u).toWord = d₂.toWord ++ middle ++ e₁.toWord ∧
      Q'.toWord = d₃.toWord ++ middle ++ e₃.toWord)
theorem Ar47.target:type_of% @Ar47.pf_target := @Ar47.pf_target
theorem Ar47.prefix_cut:type_of% @Ar47.pf_prefix_cut := @Ar47.pf_prefix_cut
theorem Ar47.suffix_cut:type_of% @Ar47.pf_suffix_cut := @Ar47.pf_suffix_cut
theorem Ar47.suffix_length:type_of% @Ar47.pf_suffix_length := @Ar47.pf_suffix_length
theorem Ar47.word:type_of% @Ar47.pf_word := @Ar47.pf_word
theorem Ar47.rank_two_middle:type_of% @Ar47.pf_rank_two_middle := @Ar47.pf_rank_two_middle
theorem Ar47.middle:type_of% @Ar47.pf_middle := @Ar47.pf_middle
theorem Ar47.geometry:type_of% @Ar47.pf_geometry := @Ar47.pf_geometry
theorem Ar47.build:type_of% @Ar47.mk := @Ar47.mk
private structure Ar50 (m:ℕ)
    (d₁ d₂ d₃:FreeGroup (Fin m)):Prop where
  pf_left:∃ c:Fin m × Bool,∃ K:ℕ,d₁.toWord = List.replicate K c
  pf_right:∃ c:Fin m × Bool,∃ K:ℕ,d₂.toWord = List.replicate K c
  pf_output:∃ c d:Fin m × Bool,∃ K L:ℕ,
    d₃.toWord = List.replicate K c ++ List.replicate L d
theorem Ar50.left:type_of% @Ar50.pf_left := @Ar50.pf_left
theorem Ar50.right:type_of% @Ar50.pf_right := @Ar50.pf_right
theorem Ar50.output:type_of% @Ar50.pf_output := @Ar50.pf_output
theorem Ar50.build:type_of% @Ar50.mk := @Ar50.mk
private def Ar23 (m n s:ℕ):Type :=
  Quot (fun A B:{X:FreeGroup (Fin m) // X ∈ canonicalWords n (s - 1) ∧
    ¬Ar5 n s ((n:ℚ) / 2 + 61) X} =>
      Ar18 n s A.val B.val)
private def Ar103 {m:ℕ} (n s:ℕ)
    (A:{X:FreeGroup (Fin m) // X ∈ canonicalWords n (s - 1) ∧
      ¬Ar5 n s ((n:ℚ) / 2 + 61) X}):Ar23 m n s :=
  Quot.mk _ A
private structure Ar26 (m n s:ℕ)
    (mul:Ar23 m n s → Ar23 m n s →
      Ar23 m n s):Prop where
  pf_prepared_product:∀ A B D:{X:FreeGroup (Fin m) //
      X ∈ canonicalWords n (s - 1) ∧ ¬Ar5 n s ((n:ℚ) / 2 + 61) X},
    ∀ p₀ q₀ X C L Q R U V:FreeGroup (Fin m),
    Ar53 m n s ((n:ℚ) / 2 + 92)
      A.val B.val p₀ q₀ X C L Q R U V →
    Relation.ReflTransGen (Ar16 n s ((n:ℚ) / 2 + 30)) C D.val →
    mul (Ar103 n s A) (Ar103 n s B) =
      Ar103 n s D
  pf_bounded_product:∀ A B D:{X:FreeGroup (Fin m) //
      X ∈ canonicalWords n (s - 1) ∧ ¬Ar5 n s ((n:ℚ) / 2 + 61) X},
    D.val = Ar108 n (s - 1) (A.val * B.val) →
    mul (Ar103 n s A) (Ar103 n s B) =
      Ar103 n s D
theorem Ar26.prepared_product:type_of% @Ar26.pf_prepared_product := @Ar26.pf_prepared_product
theorem Ar26.bounded_product:type_of% @Ar26.pf_bounded_product := @Ar26.pf_bounded_product
theorem Ar26.build:type_of% @Ar26.mk := @Ar26.mk
private noncomputable def Ar106 {m:ℕ} (n s:ℕ)
    (A B:Ar23 m n s):Ar23 m n s := by
  classical
  exact (if hex:∃ mul:Ar23 m n s → Ar23 m n s →
      Ar23 m n s,Ar26 m n s mul then
    Classical.choose hex else fun a _ => a) A B
private noncomputable def Ar105 {m:ℕ} (n s:ℕ)
    (A:Ar23 m n s):Ar23 m n s := by
  classical
  let representative := Quot.out A
  exact if h:representative.val⁻¹ ∈ canonicalWords n (s - 1) ∧
      ¬Ar5 n s ((n:ℚ) / 2 + 61) representative.val⁻¹ then
    Ar103 n s ⟨representative.val⁻¹,h⟩ else A
private def Ar107 {m:ℕ} (n s:ℕ)
    (hOne:(1:FreeGroup (Fin m)) ∈ canonicalWords n (s - 1) ∧
      ¬Ar5 (m := m) n s ((n:ℚ) / 2 + 61) 1):Ar23 m n s :=
  Ar103 n s ⟨1,hOne⟩
private structure Ar27 (m n s:ℕ)
    (hOne:(1:FreeGroup (Fin m)) ∈ canonicalWords n (s - 1) ∧
      ¬Ar5 (m := m) n s ((n:ℚ) / 2 + 61) 1):Prop where
  pf_assoc:∀ a b c:Ar23 m n s,
    Ar106 n s (Ar106 n s a b) c =
      Ar106 n s a (Ar106 n s b c)
  pf_one_mul:∀ a:Ar23 m n s,
    Ar106 n s (Ar107 n s hOne) a = a
  pf_mul_one:∀ a:Ar23 m n s,
    Ar106 n s a (Ar107 n s hOne) = a
  pf_inv_mul_cancel:∀ a:Ar23 m n s,
    Ar106 n s (Ar105 n s a) a = Ar107 n s hOne
theorem Ar27.assoc:type_of% @Ar27.pf_assoc := @Ar27.pf_assoc
theorem Ar27.one_mul:type_of% @Ar27.pf_one_mul := @Ar27.pf_one_mul
theorem Ar27.mul_one:type_of% @Ar27.pf_mul_one := @Ar27.pf_mul_one
theorem Ar27.inv_mul_cancel:type_of% @Ar27.pf_inv_mul_cancel := @Ar27.pf_inv_mul_cancel
theorem Ar27.build:type_of% @Ar27.mk := @Ar27.mk
private noncomputable def Ar104 {m:ℕ} (n s:ℕ)
    (hOne:(1:FreeGroup (Fin m)) ∈ canonicalWords n (s - 1) ∧
      ¬Ar5 (m := m) n s ((n:ℚ) / 2 + 61) 1)
    (laws:Ar27 m n s hOne):Group (Ar23 m n s) where
  mul := Ar106 n s
  mul_assoc := laws.assoc
  one := Ar107 n s hOne
  one_mul := laws.one_mul
  mul_one := laws.mul_one
  inv := Ar105 n s
  inv_mul_cancel := laws.inv_mul_cancel
private structure Ar28 (m n s:ℕ)
    (A B D:FreeGroup (Fin m)):Prop where
  pf_left:A ∈ canonicalWords n (s - 1)
  pf_right:B ∈ canonicalWords n (s - 1)
  pf_left_bounded:¬Ar5 n s ((n:ℚ) / 2 + 92) A
  pf_right_bounded:¬Ar5 n s ((n:ℚ) / 2 + 92) B
  pf_canonical:D ∈ canonicalWords n (s - 1)
  pf_bounded:¬Ar5 n s ((n:ℚ) / 2 + 61) D
  pf_history:∃ p₀ q₀ X C L Q R U V:FreeGroup (Fin m),
    Ar53 m n s ((n:ℚ) / 2 + 92)
      A B p₀ q₀ X C L Q R U V ∧
    Relation.ReflTransGen (Ar16 n s ((n:ℚ) / 2 + 30)) C D
theorem Ar28.left:type_of% @Ar28.pf_left := @Ar28.pf_left
theorem Ar28.right:type_of% @Ar28.pf_right := @Ar28.pf_right
theorem Ar28.left_bounded:type_of% @Ar28.pf_left_bounded := @Ar28.pf_left_bounded
theorem Ar28.right_bounded:type_of% @Ar28.pf_right_bounded := @Ar28.pf_right_bounded
theorem Ar28.canonical:type_of% @Ar28.pf_canonical := @Ar28.pf_canonical
theorem Ar28.bounded:type_of% @Ar28.pf_bounded := @Ar28.pf_bounded
theorem Ar28.history:type_of% @Ar28.pf_history := @Ar28.pf_history
theorem Ar28.build:type_of% @Ar28.mk := @Ar28.mk
private structure Ar62 {ι:Type*} [LinearOrder ι]
    (m n r:ℕ) (E:ι → ι → Prop) [DecidableRel E] (S:Finset ι)
    (d:ℕ) (core:List (Fin m × Bool)) (Jp:FreeGroup (Fin m))
    (A:FreeGroup (Fin m))
    (zuf:ι → List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (j:ι) (observer:List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (root:FreeGroup (Fin m)) (left right:List (Fin m × Bool)):Prop where
  pf_inactive:j ∉ S
  pf_maximal:Ar11 n r A observer.1 observer.2.1 observer.2.2
  pf_relator:root ^ n ∈ rankRels n r
  pf_fractional:∃ K:ℕ,observer.2.1 <+: (List.replicate K root.toWord).flatten
  pf_period_length:root.toWord.length = d
  pf_core_relator:Jp ^ n ∈ rankRels n r
  pf_core_period_length:Jp.toWord.length = d
  pf_core_fractional:∃ K:ℕ,core <+: (List.replicate K Jp.toWord).flatten
  pf_core_long:16 * d ≤ core.length
  pf_core_decomposition:observer.2.1 = left ++ core ++ right
  pf_lower:(16 + 31 * (S.filter (E j)).card) * d ≤ observer.2.1.length
  pf_order_left:∀ i ∈ S,i < j → (zuf i).1.length < observer.1.length
  pf_order_right:∀ i ∈ S,j < i → observer.1.length < (zuf i).1.length
  pf_separated_left:∀ i ∈ S,i < j → ¬E i j → Ar14 n r A (zuf i) observer
  pf_separated_right:∀ i ∈ S,j < i → ¬E i j → Ar14 n r A observer (zuf i)
  pf_reserve_left:∀ i ∈ S,E i j → i < j → 31 * d ≤ left.length
  pf_reserve_right:∀ i ∈ S,E i j → j < i → 31 * d ≤ right.length
theorem Ar62.inactive:type_of% @Ar62.pf_inactive := @Ar62.pf_inactive
theorem Ar62.maximal:type_of% @Ar62.pf_maximal := @Ar62.pf_maximal
theorem Ar62.relator:type_of% @Ar62.pf_relator := @Ar62.pf_relator
theorem Ar62.fractional:type_of% @Ar62.pf_fractional := @Ar62.pf_fractional
theorem Ar62.period_length:type_of% @Ar62.pf_period_length := @Ar62.pf_period_length
theorem Ar62.core_relator:type_of% @Ar62.pf_core_relator := @Ar62.pf_core_relator
theorem Ar62.core_period_length:type_of% @Ar62.pf_core_period_length := @Ar62.pf_core_period_length
theorem Ar62.core_fractional:type_of% @Ar62.pf_core_fractional := @Ar62.pf_core_fractional
theorem Ar62.core_long:type_of% @Ar62.pf_core_long := @Ar62.pf_core_long
theorem Ar62.core_decomposition:type_of% @Ar62.pf_core_decomposition := @Ar62.pf_core_decomposition
theorem Ar62.lower:type_of% @Ar62.pf_lower := @Ar62.pf_lower
theorem Ar62.order_left:type_of% @Ar62.pf_order_left := @Ar62.pf_order_left
theorem Ar62.order_right:type_of% @Ar62.pf_order_right := @Ar62.pf_order_right
theorem Ar62.separated_left:type_of% @Ar62.pf_separated_left := @Ar62.pf_separated_left
theorem Ar62.separated_right:type_of% @Ar62.pf_separated_right := @Ar62.pf_separated_right
theorem Ar62.reserve_left:type_of% @Ar62.pf_reserve_left := @Ar62.pf_reserve_left
theorem Ar62.reserve_right:type_of% @Ar62.pf_reserve_right := @Ar62.pf_reserve_right
theorem Ar62.build:type_of% @Ar62.mk := @Ar62.mk
private structure Ar30 (m n r N:ℕ)
    (E:Fin N → Fin N → Prop) [DecidableRel E] (zH:Fin N → ℕ)
    (zX:Finset (Fin N) → FreeGroup (Fin m))
    (zA:Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (zE:Finset (Fin N) → Fin N → FreeGroup (Fin m))
    (j:Fin N) (core:List (Fin m × Bool)) (Jp:FreeGroup (Fin m))
    (qM:Finset (Fin N) →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (Qa:Finset (Fin N) → FreeGroup (Fin m))
    (qX qL:Finset (Fin N) → List (Fin m × Bool)):Prop where
  pf_stage:∀ T ⊆ Finset.univ.erase j,Ar62 m n r E
    (Finset.univ \ insert j T) (zH j) core Jp
    (zX (insert j T)) (zA (insert j T)) j
    (qM T) (Qa T) (qX T) (qL T)
  pf_face:∀ T ⊆ Finset.univ.erase j,∀ i ∈ (Finset.univ.erase j) \ T,
    Ar63 m n r E i j (zH j)
      (zX (insert j (insert i T))) (qM T) (Qa T)
      core (qX T) (qL T)
      (qM (insert i T)) (Qa (insert i T))
      (qX (insert i T)) (qL (insert i T))
  pf_recovery:∀ T ⊆ Finset.univ.erase j,
    zX T = Ar108 n (r - 1)
      (FreeGroup.mk (qM T).1 * (Qa T ^ n)⁻¹ *
        FreeGroup.mk (qM T).2.1 * FreeGroup.mk (qM T).2.2) ∧
    IsRankTurn n r (zX (insert j T)) (zX T)
  pf_diagram:∀ T ⊆ Finset.univ.erase j,
    ∃ p d₁ d₂ d₃ e:FreeGroup (Fin m),∃ middle tail:List (Fin m × Bool),
      Ar36 m n r (zA T j).1
        ((zE T j ^ n)⁻¹ * FreeGroup.mk (zA T j).2.1).toWord
        (zX (insert j T)) p d₁ d₂ d₃ e (Qa T) middle tail
        (qM T) (zH j)
  pf_budgets:∀ T ⊆ Finset.univ.erase j,
    (n - 30) * zH j < (zA T j).2.1.length + (qM T).2.1.length ∧
    (zA T j).2.1.length + (qM T).2.1.length < (n + 30) * zH j
  pf_locality:∀ T ⊆ Finset.univ.erase j,
    (qM T).2.1 = (qM (T.filter (E j))).2.1 ∧
    Qa T = Qa (T.filter (E j)) ∧
    qX T = qX (T.filter (E j)) ∧
    qL T = qL (T.filter (E j))
  pf_diameter:∀ T U,T ⊆ Finset.univ.erase j → U ⊆ Finset.univ.erase j →
    (qM T).2.1.length < (qM U).2.1.length + 62 * zH j ∧
    (qM U).2.1.length < (qM T).2.1.length + 62 * zH j
theorem Ar30.stage:type_of% @Ar30.pf_stage := @Ar30.pf_stage
theorem Ar30.face:type_of% @Ar30.pf_face := @Ar30.pf_face
theorem Ar30.recovery:type_of% @Ar30.pf_recovery := @Ar30.pf_recovery
theorem Ar30.diagram:type_of% @Ar30.pf_diagram := @Ar30.pf_diagram
theorem Ar30.budgets:type_of% @Ar30.pf_budgets := @Ar30.pf_budgets
theorem Ar30.locality:type_of% @Ar30.pf_locality := @Ar30.pf_locality
theorem Ar30.diameter:type_of% @Ar30.pf_diameter := @Ar30.pf_diameter
theorem Ar30.build:type_of% @Ar30.mk := @Ar30.mk
private structure Ar25 (m n s:ℕ)
    (hOne:(1:FreeGroup (Fin m)) ∈ canonicalWords n (s - 1) ∧
      ¬Ar5 (m := m) n s ((n:ℚ) / 2 + 61) 1)
    (generators:Fin m → Ar23 m n s):Prop where
  pf_collects:∀ A:{X:FreeGroup (Fin m) // X ∈ canonicalWords n (s - 1) ∧
      ¬Ar5 n s ((n:ℚ) / 2 + 61) X},
    ¬Ar5 n s ((n:ℚ) / 2 + 46) A.val →
      A.val.toWord.foldl (fun a x => Ar106 n s a
        (cond x.2 (generators x.1) (Ar105 n s (generators x.1))))
        (Ar107 n s hOne) = Ar103 n s A
  pf_collects_prefixes:∀ (C:FreeGroup (Fin m))
      (hC:Ar108 n (s - 1) C ∈ canonicalWords n (s - 1) ∧
        ¬Ar5 n s ((n:ℚ) / 2 + 61) (Ar108 n (s - 1) C)),
    (∀ j,j ≤ C.toWord.length → ¬Ar5 n s ((n:ℚ) / 2 + 61)
      (Ar108 n (s - 1) (FreeGroup.mk (C.toWord.take j)))) →
      C.toWord.foldl (fun a x => Ar106 n s a
        (cond x.2 (generators x.1) (Ar105 n s (generators x.1))))
        (Ar107 n s hOne) =
          Ar103 n s ⟨Ar108 n (s - 1) C,hC⟩
theorem Ar25.collects:type_of% @Ar25.pf_collects := @Ar25.pf_collects
theorem Ar25.collects_prefixes:type_of% @Ar25.pf_collects_prefixes := @Ar25.pf_collects_prefixes
theorem Ar25.build:type_of% @Ar25.mk := @Ar25.mk
private structure Ar69 (N:ℕ)
    (cost:Fin N → Bool → Bool → Bool → ℚ)
    (Zq:Fin N → Bool → Bool × Bool)
    (zU zR:Fin N → Bool → Prop):Prop where
  pf_left:∀ j i,i ⋖ j → ∀ own,
    (∃ l q l' q',cost i l own q ≤ cost i l' (!own) q') → zU j own
  pf_right:∀ j i,j ⋖ i → ∀ own,
    (∃ l q l' q',cost i l own q ≤ cost i l' (!own) q') → zR j own
  pf_left_boundary:∀ j,(∀ i,¬i ⋖ j) → ∀ own,zU j own
  pf_right_boundary:∀ j,(∀ i,¬j ⋖ i) → ∀ own,zR j own
  pf_minimum_le:∀ j own (p:Bool × Bool),zU j p.1 ∧ zR j p.2 →
    cost j (Zq j own).1 own (Zq j own).2 ≤ cost j p.1 own p.2
theorem Ar69.left:type_of% @Ar69.pf_left := @Ar69.pf_left
theorem Ar69.right:type_of% @Ar69.pf_right := @Ar69.pf_right
theorem Ar69.left_boundary:type_of% @Ar69.pf_left_boundary := @Ar69.pf_left_boundary
theorem Ar69.right_boundary:type_of% @Ar69.pf_right_boundary := @Ar69.pf_right_boundary
theorem Ar69.minimum_le:type_of% @Ar69.pf_minimum_le := @Ar69.pf_minimum_le
theorem Ar69.build:type_of% @Ar69.mk := @Ar69.mk
private structure Ar24 (m n s:ℕ) (G:Type) [Group G]
    (zik:{A:FreeGroup (Fin m) // A ∈ canonicalWords n (s - 1) ∧
      ¬Ar5 n s ((n:ℚ) / 2 + 61) A} → G)
    (generators:Fin m → G):Prop where
  pf_class_eq_iff:∀ A B,zik A = zik B ↔
    Ar18 n s A.val B.val
  pf_collects:∀ A,¬Ar5 n s ((n:ℚ) / 2 + 46) A.val →
    FreeGroup.lift generators A.val = zik A
  pf_collects_prefixes:∀ (C:FreeGroup (Fin m))
    (hC:Ar108 n (s - 1) C ∈ canonicalWords n (s - 1) ∧
      ¬Ar5 n s ((n:ℚ) / 2 + 61) (Ar108 n (s - 1) C)),
    (∀ j,j ≤ C.toWord.length → ¬Ar5 n s ((n:ℚ) / 2 + 61)
      (Ar108 n (s - 1) (FreeGroup.mk (C.toWord.take j)))) →
    FreeGroup.lift generators C = zik ⟨Ar108 n (s - 1) C,hC⟩
  pf_classes_surjective:Function.Surjective zik
theorem Ar24.class_eq_iff:type_of% @Ar24.pf_class_eq_iff := @Ar24.pf_class_eq_iff
theorem Ar24.collects:type_of% @Ar24.pf_collects := @Ar24.pf_collects
theorem Ar24.collects_prefixes:type_of% @Ar24.pf_collects_prefixes := @Ar24.pf_collects_prefixes
theorem Ar24.classes_surjective:type_of% @Ar24.pf_classes_surjective := @Ar24.pf_classes_surjective
theorem Ar24.build:type_of% @Ar24.mk := @Ar24.mk
private noncomputable def Ar111 {m:ℕ} (n r:ℕ) (A:FreeGroup (Fin m)):ℚ := by
  classical
  exact if h:16 ≤ n ∧ 0 < r then
    ∑ p ∈ (bl750 n r h.1 h.2 A 78 (by norm_num)).toFinset,
      (p.1.2.1.length:ℚ) / (p.2.toWord.length:ℚ)
  else 0
private structure Ar72 (m n s:ℕ) (A:FreeGroup (Fin m))
    (zfC ziz:ℚ) (bit:Bool):Prop where
  pf_realizes :
    ∃ (M:ℕ) (zH:Fin M → ℕ),
    ∃ ZJ:Fin M → List (Fin m × Bool),∃ z8:Fin M → FreeGroup (Fin m),
    ∃ zX:Finset (Fin M) → FreeGroup (Fin m),
    ∃ zA:Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool),
    ∃ zE:Finset (Fin M) → Fin M → FreeGroup (Fin m),
    ∃ z4 zS:Finset (Fin M) → Fin M → List (Fin m × Bool),
    ∃ Zv:Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool),
    ∃ Ze:Finset (Fin M) → Fin M → FreeGroup (Fin m),
    ∃ zj:Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool),
    ∃ zD:Finset (Fin M) → Fin M → FreeGroup (Fin m),
    ∃ zO zL:Finset (Fin M) → Fin M → List (Fin m × Bool),
    ∃ zV:Fin M → Bool → List (Fin m × Bool),
    ∃ zK:Fin M → Bool → FreeGroup (Fin m),
    ∃ cost:Fin M → Bool → Bool → Bool → ℚ,
    ∃ z9:Fin M → Fin M → Prop,
    ∃ zU zR:Fin M → Bool → Prop,
    ∃ Zq:Fin M → Bool → Bool × Bool,
    ∃ Zw:Fin M → Bool → Finset (Fin M),∃ choice:ℕ → Bool,∃ j:Fin M,
      Ar79 m n s M A zH ZJ z8 zX zA zE
        z4 zS Zv Ze zj zD zO zL
        zV zK cost z9 zU zR Zq Zw choice ∧
      zfC = cost j (Zq j false).1 false (Zq j false).2 ∧
      ziz = cost j (Zq j true).1 true (Zq j true).2 ∧ bit = choice j.val
theorem Ar72.realizes:type_of% @Ar72.pf_realizes := @Ar72.pf_realizes
theorem Ar72.build:type_of% @Ar72.mk := @Ar72.mk
open scoped Classical
private structure Ar74 (m n s:ℕ) (A:FreeGroup (Fin m))
    (zfV:Bool → Bool × Bool → ℚ) (allowed:Bool × Bool → Prop):Prop where
  pf_realizes :
    ∃ (M:ℕ) (zH:Fin M → ℕ),
    ∃ ZJ:Fin M → List (Fin m × Bool),∃ z8:Fin M → FreeGroup (Fin m),
    ∃ zX:Finset (Fin M) → FreeGroup (Fin m),
    ∃ zA:Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool),
    ∃ zE:Finset (Fin M) → Fin M → FreeGroup (Fin m),
    ∃ z4 zS:Finset (Fin M) → Fin M → List (Fin m × Bool),
    ∃ Zv:Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool),
    ∃ Ze:Finset (Fin M) → Fin M → FreeGroup (Fin m),
    ∃ zj:Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool),
    ∃ zD:Finset (Fin M) → Fin M → FreeGroup (Fin m),
    ∃ zO zL:Finset (Fin M) → Fin M → List (Fin m × Bool),
    ∃ zV:Fin M → Bool → List (Fin m × Bool),
    ∃ zK:Fin M → Bool → FreeGroup (Fin m),
    ∃ cost:Fin M → Bool → Bool → Bool → ℚ,
    ∃ z9:Fin M → Fin M → Prop,
    ∃ zU zR:Fin M → Bool → Prop,
    ∃ Zq:Fin M → Bool → Bool × Bool,
    ∃ Zw:Fin M → Bool → Finset (Fin M),∃ choice:ℕ → Bool,∃ j:Fin M,
      Ar79 m n s M A zH ZJ z8 zX zA zE
        z4 zS Zv Ze zj zD zO zL
        zV zK cost z9 zU zR Zq Zw choice ∧

      ∀ own:Bool,
        (∀ p:Bool × Bool,allowed p → ∃ q:Bool × Bool,
          zU j q.1 ∧ zR j q.2 ∧
            cost j q.1 own q.2 = zfV own p) ∧
        (∀ q:Bool × Bool,zU j q.1 ∧ zR j q.2 →
          ∃ p:Bool × Bool,allowed p ∧ zfV own p = cost j q.1 own q.2)
theorem Ar74.realizes:type_of% @Ar74.pf_realizes := @Ar74.pf_realizes
theorem Ar74.build:type_of% @Ar74.mk := @Ar74.mk
private structure Ar73 (m n s:ℕ) (A:FreeGroup (Fin m))
    (period:ℕ) (ze8:Bool → Bool × Bool → List (Fin m × Bool)) (allowed:Bool × Bool → Prop):Prop where
  pf_realizes :
    ∃ (M:ℕ) (zH:Fin M → ℕ),
    ∃ ZJ:Fin M → List (Fin m × Bool),∃ z8:Fin M → FreeGroup (Fin m),
    ∃ zX:Finset (Fin M) → FreeGroup (Fin m),
    ∃ zA:Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool),
    ∃ zE:Finset (Fin M) → Fin M → FreeGroup (Fin m),
    ∃ z4 zS:Finset (Fin M) → Fin M → List (Fin m × Bool),
    ∃ Zv:Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool),
    ∃ Ze:Finset (Fin M) → Fin M → FreeGroup (Fin m),
    ∃ zj:Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool),
    ∃ zD:Finset (Fin M) → Fin M → FreeGroup (Fin m),
    ∃ zO zL:Finset (Fin M) → Fin M → List (Fin m × Bool),
    ∃ zV:Fin M → Bool → List (Fin m × Bool),
    ∃ zK:Fin M → Bool → FreeGroup (Fin m),
    ∃ cost:Fin M → Bool → Bool → Bool → ℚ,
    ∃ z9:Fin M → Fin M → Prop,
    ∃ zU zR:Fin M → Bool → Prop,
    ∃ Zq:Fin M → Bool → Bool × Bool,
    ∃ Zw:Fin M → Bool → Finset (Fin M),∃ choice:ℕ → Bool,∃ j:Fin M,
      Ar79 m n s M A zH ZJ z8 zX zA zE
        z4 zS Zv Ze zj zD zO zL
        zV zK cost z9 zU zR Zq Zw choice ∧
      period = zH j ∧ ∀ own:Bool,
        (∀ p:Bool × Bool,allowed p → ∃ q:Bool × Bool,
          zU j q.1 ∧ zR j q.2 ∧
            (zj (if own then insert j (Finset.univ.filter (fun i:Fin M =>
              (i ⋖ j ∧ q.1 = true) ∨ (j ⋖ i ∧ q.2 = true)))
            else Finset.univ.filter (fun i:Fin M =>
              (i ⋖ j ∧ q.1 = true) ∨ (j ⋖ i ∧ q.2 = true))) j).2.1 = ze8 own p) ∧
        (∀ q:Bool × Bool,zU j q.1 ∧ zR j q.2 →
          ∃ p:Bool × Bool,allowed p ∧ ze8 own p =
            (zj (if own then insert j (Finset.univ.filter (fun i:Fin M =>
              (i ⋖ j ∧ q.1 = true) ∨ (j ⋖ i ∧ q.2 = true)))
            else Finset.univ.filter (fun i:Fin M =>
              (i ⋖ j ∧ q.1 = true) ∨ (j ⋖ i ∧ q.2 = true))) j).2.1)
theorem Ar73.realizes:type_of% @Ar73.pf_realizes := @Ar73.pf_realizes
theorem Ar73.build:type_of% @Ar73.mk := @Ar73.mk
private structure Ar51 (m n s:ℕ):Prop where
  pf_extend:∀ a:FreeGroup (Fin m),IsPrimitive a →
    a ^ n ∉ (⋃ i ≤ s,rankRels n i) → ∀ L₁ R₁ L₂ R₂:FreeGroup (Fin m),
      FreeGroup.IsReduced (L₁.toWord ++ (List.replicate 15 a.toWord).flatten ++ R₁.toWord) →
      FreeGroup.IsReduced (L₂.toWord ++ (List.replicate 15 a.toWord).flatten ++ R₂.toWord) →
      L₁ * a ^ 15 * R₁ ∈ canonicalWords n s → L₂ * a ^ 15 * R₂ ∈ canonicalWords n s →
      ∀ N,15 ≤ N → L₁ * a ^ N * R₂ ∈ canonicalWords n s ∧
        FreeGroup.IsReduced (L₁.toWord ++ (List.replicate N a.toWord).flatten ++ R₂.toWord)
theorem Ar51.extend:type_of% @Ar51.pf_extend := @Ar51.pf_extend
theorem Ar51.build:type_of% @Ar51.mk := @Ar51.mk
private structure Ar54 (m n s:ℕ)
    (zC:ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)):Prop extends
      Ar51 m n s where
  pf_triangle:∀ A ∈ canonicalWords (m := m) n s,∀ B ∈ canonicalWords n s,
    let (p,q,X,d₁,d₂,d₃) := zC s A B
    Ar85 n s A B p q X d₁ d₂ d₃ ∧
      (0 < s →
        let (p₀,q₀,X₀,e₁,e₂,e₃) := zC (s - 1) A B
        X = X₀ ∧ p.toWord <+: p₀.toWord ∧ q.toWord <:+ q₀.toWord ∧
          (d₁ = e₁ → d₂ = e₂ → d₃ = e₃))
theorem Ar54.asAr51:type_of% @Ar54.toAr51 := @Ar54.toAr51
theorem Ar54.triangle:type_of% @Ar54.pf_triangle := @Ar54.pf_triangle
theorem Ar54.build:type_of% @Ar54.mk := @Ar54.mk
private structure Ar59 (m n s:ℕ)
    (A B p q X M₁ M₂ M₃:FreeGroup (Fin m)):Prop where
  pf_left:A.toWord = p.toWord ++ M₁.toWord ++ X.toWord
  pf_right:B.toWord = X⁻¹.toWord ++ M₂.toWord ++ q.toWord
  pf_reduced:FreeGroup.IsReduced (p.toWord ++ M₁.toWord ++ M₂.toWord ++ q.toWord)
  pf_output:(Ar108 n s (A * B)).toWord = p.toWord ++ M₃.toWord ++ q.toWord
  pf_output_free:Ar12 n s 15 M₃
theorem Ar59.left:type_of% @Ar59.pf_left := @Ar59.pf_left
theorem Ar59.right:type_of% @Ar59.pf_right := @Ar59.pf_right
theorem Ar59.reduced:type_of% @Ar59.pf_reduced := @Ar59.pf_reduced
theorem Ar59.output:type_of% @Ar59.pf_output := @Ar59.pf_output
theorem Ar59.output_free:type_of% @Ar59.pf_output_free := @Ar59.pf_output_free
theorem Ar59.build:type_of% @Ar59.mk := @Ar59.mk
private structure Ar52 (m n r:ℕ)
    (a p₀ e₁ e₃:FreeGroup (Fin m)):Prop where
  pf_triangle:Ar7 n r e₁ 1 e₃
  pf_left:a.toWord = p₀.toWord ++ e₁.toWord
  pf_output:(Ar108 n r a).toWord = p₀.toWord ++ e₃.toWord
  pf_rankOne:r = 1 → e₁ = 1 ∧ e₃ = 1
theorem Ar52.triangle:type_of% @Ar52.pf_triangle := @Ar52.pf_triangle
theorem Ar52.left:type_of% @Ar52.pf_left := @Ar52.pf_left
theorem Ar52.output:type_of% @Ar52.pf_output := @Ar52.pf_output
theorem Ar52.rankOne:type_of% @Ar52.pf_rankOne := @Ar52.pf_rankOne
theorem Ar52.build:type_of% @Ar52.mk := @Ar52.mk
private structure Ar35 (m n s:ℕ)
    {zC:ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (B:FreeGroup (Fin m)) (L u R:List (Fin m × Bool))
    (a P Q:FreeGroup (Fin m)):Prop where
  pf_diagram:∃ d₁ d₂ d₃ e₁ e₂ e₃:FreeGroup (Fin m),∃ middle:List (Fin m × Bool),
    Ar7 n (s - 1) d₁ d₂ d₃ ∧
    Ar7 n (s - 1) e₁ e₂ e₃ ∧
    (s = 2 → Ar50 m d₁ d₂ d₃ ∧
      Ar50 m e₁ e₂ e₃) ∧
    L = P.toWord ++ d₁.toWord ∧ R = e₂.toWord ++ Q.toWord ∧
    ((a ^ n)⁻¹ * FreeGroup.mk u).toWord = d₂.toWord ++ middle ++ e₁.toWord ∧
    B.toWord = P.toWord ++ d₃.toWord ++ middle ++ e₃.toWord ++ Q.toWord ∧
    (∃ H K p q X:FreeGroup (Fin m),
      H ∈ canonicalWords n (s - 1) ∧ K ∈ canonicalWords n (s - 1) ∧
      zC (s - 1) H K = (p,q,X,d₁,d₂,d₃)) ∧
    (∃ H K p q X:FreeGroup (Fin m),
      H ∈ canonicalWords n (s - 1) ∧ K ∈ canonicalWords n (s - 1) ∧
      zC (s - 1) H K = (p,q,X,e₁,e₂,e₃))
theorem Ar35.diagram:type_of% @Ar35.pf_diagram := @Ar35.pf_diagram
theorem Ar35.build:type_of% @Ar35.mk := @Ar35.mk
private structure Ar66 (m n s:ℕ)
    {zC:ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (C W L R p q:FreeGroup (Fin m)):Prop where
  pf_run:∃ (N:ℕ) (zH:Fin N → ℕ),
    ∃ ZJ:Fin N → List (Fin m × Bool),∃ z8:Fin N → FreeGroup (Fin m),
    ∃ zX:Finset (Fin N) → FreeGroup (Fin m),
    ∃ zA:Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool),
    ∃ zE:Finset (Fin N) → Fin N → FreeGroup (Fin m),
    ∃ z4 zS:Finset (Fin N) → Fin N → List (Fin m × Bool),
    ∃ Zv:Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool),
    ∃ Ze:Finset (Fin N) → Fin N → FreeGroup (Fin m),
    ∃ zj:Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool),
    ∃ zD:Finset (Fin N) → Fin N → FreeGroup (Fin m),
    ∃ zO zL:Finset (Fin N) → Fin N → List (Fin m × Bool),
    ∃ zV:Fin N → Bool → List (Fin m × Bool),
    ∃ zK:Fin N → Bool → FreeGroup (Fin m),
    ∃ cost:Fin N → Bool → Bool → Bool → ℚ,
    ∃ z9:Fin N → Fin N → Prop,
    ∃ zU zR:Fin N → Bool → Prop,
    ∃ Zq:Fin N → Bool → Bool × Bool,
    ∃ Zw:Fin N → Bool → Finset (Fin N),∃ choice:ℕ → Bool,
      Ar79 m n s N C zH ZJ z8 zX zA zE
        z4 zS Zv Ze zj zD zO zL
        zV zK cost z9 zU zR Zq Zw choice ∧
      let mask := Finset.univ.filter (fun i:Fin N => choice i.val = true);
      W = zX mask ∧
      ((mask = ∅ ∧ p = L ∧ q = R) ∨
        ∃ i j:Fin N,∃ P Qᵢ Pⱼ Q:FreeGroup (Fin m),
          i ∈ mask ∧ j ∈ mask ∧
          (∀ k ∈ mask,i ≤ k ∧ k ≤ j) ∧
          Ar35 (zC := zC) m n s (zX {i})
            (zA ∅ i).1 (zA ∅ i).2.1 (zA ∅ i).2.2
            (zE ∅ i) P Qᵢ ∧
          Ar35 (zC := zC) m n s (zX {j})
            (zA ∅ j).1 (zA ∅ j).2.1 (zA ∅ j).2.2
            (zE ∅ j) Pⱼ Q ∧
          (∀ T,T ⊆ mask → i ∈ T → P.toWord <+: (zX T).toWord) ∧
          (∀ T,T ⊆ mask → j ∈ T → Q.toWord <:+ (zX T).toWord) ∧
          p.toWord <+: L.toWord ∧ p.toWord <+: P.toWord ∧ (p = L ∨ p = P) ∧
          q.toWord <:+ R.toWord ∧ q.toWord <:+ Q.toWord ∧ (q = R ∨ q = Q))
theorem Ar66.run:type_of% @Ar66.pf_run := @Ar66.pf_run
theorem Ar66.build:type_of% @Ar66.mk := @Ar66.mk
private structure Ar22 (m n s:ℕ)
    {zC:ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (A B p₀ q₀ X C L R W p q M₁ M₂ M₃:FreeGroup (Fin m)):Prop where
  pf_left:A.toWord = p.toWord ++ M₁.toWord ++ X.toWord
  pf_right:B.toWord = X⁻¹.toWord ++ M₂.toWord ++ q.toWord
  pf_reduced:FreeGroup.IsReduced (p.toWord ++ M₁.toWord ++ M₂.toWord ++ q.toWord)
  pf_word:W.toWord = p.toWord ++ M₃.toWord ++ q.toWord
  pf_retained_prefix:p.toWord <+: p₀.toWord
  pf_retained_suffix:q.toWord <:+ q₀.toWord
  pf_affected:Ar66 (zC := zC) m n s C W L R p q
  pf_aligned:p = p₀ → q = q₀ → W = Ar108 n (s - 1) (A * B)
theorem Ar22.left:type_of% @Ar22.pf_left := @Ar22.pf_left
theorem Ar22.right:type_of% @Ar22.pf_right := @Ar22.pf_right
theorem Ar22.reduced:type_of% @Ar22.pf_reduced := @Ar22.pf_reduced
theorem Ar22.word:type_of% @Ar22.pf_word := @Ar22.pf_word
theorem Ar22.retained_prefix:type_of% @Ar22.pf_retained_prefix := @Ar22.pf_retained_prefix
theorem Ar22.retained_suffix:type_of% @Ar22.pf_retained_suffix := @Ar22.pf_retained_suffix
theorem Ar22.affected:type_of% @Ar22.pf_affected := @Ar22.pf_affected
theorem Ar22.aligned:type_of% @Ar22.pf_aligned := @Ar22.pf_aligned
theorem Ar22.build:type_of% @Ar22.mk := @Ar22.mk
private structure Ar48 (m:ℕ)
    (a p₀ W p M₁ M₃:FreeGroup (Fin m)):Prop where
  pf_left:a.toWord = p.toWord ++ M₁.toWord
  pf_word:W.toWord = p.toWord ++ M₃.toWord
  pf_retained_prefix:p.toWord <+: p₀.toWord
  pf_maximal_prefix:∀ P:List (Fin m × Bool),P <+: p₀.toWord → P <+: W.toWord →
    P.length ≤ p.toWord.length
theorem Ar48.left:type_of% @Ar48.pf_left := @Ar48.pf_left
theorem Ar48.word:type_of% @Ar48.pf_word := @Ar48.pf_word
theorem Ar48.retained_prefix:type_of% @Ar48.pf_retained_prefix := @Ar48.pf_retained_prefix
theorem Ar48.maximal_prefix:type_of% @Ar48.pf_maximal_prefix := @Ar48.pf_maximal_prefix
theorem Ar48.build:type_of% @Ar48.mk := @Ar48.mk
private structure Ar64 (m n:ℕ)
    (W:FreeGroup (Fin m)) (v:List (Fin m × Bool))
    (L u W₀ D z E W₁ w R:List (Fin m × Bool))
    (correction:List (Fin m × Bool) → Prop):Prop where
  pf_word:W.toWord = L ++ u ++ W₀ ++ D ++ z ++ E ++ W₁ ++ w ++ R
  pf_observed:v <:+: u ++ W₀ ++ D ++ z ++ E ++ W₁ ++ w
  pf_periodic:∀ B ∈ [u,z,w],∃ b:FreeGroup (Fin m),∃ K:ℕ,
    b ^ n ∈ rankRels n 2 ∧ B <:+: (List.replicate K b.toWord).flatten
  pf_corrections:∀ B ∈ [W₀,D,E,W₁],correction B
theorem Ar64.word:type_of% @Ar64.pf_word := @Ar64.pf_word
theorem Ar64.observed:type_of% @Ar64.pf_observed := @Ar64.pf_observed
theorem Ar64.periodic:type_of% @Ar64.pf_periodic := @Ar64.pf_periodic
theorem Ar64.corrections:type_of% @Ar64.pf_corrections := @Ar64.pf_corrections
theorem Ar64.build:type_of% @Ar64.mk := @Ar64.mk
private structure Ar75 (m n s:ℕ) (A:FreeGroup (Fin m))
    (zfC ziz:ℚ) (bit:Bool)
    (a shifted:FreeGroup (Fin m)) (positive negative:List (Fin m × Bool))
    (Iu Iv Fu Fv:ℕ) (u₀ v₀ c d:List (Fin m × Bool)):Prop where
  pf_realizes :
    ∃ (M:ℕ) (zH:Fin M → ℕ),
    ∃ ZJ:Fin M → List (Fin m × Bool),∃ z8:Fin M → FreeGroup (Fin m),
    ∃ zX:Finset (Fin M) → FreeGroup (Fin m),
    ∃ zA:Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool),
    ∃ zE:Finset (Fin M) → Fin M → FreeGroup (Fin m),
    ∃ z4 zS:Finset (Fin M) → Fin M → List (Fin m × Bool),
    ∃ Zv:Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool),
    ∃ Ze:Finset (Fin M) → Fin M → FreeGroup (Fin m),
    ∃ zj:Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool),
    ∃ zD:Finset (Fin M) → Fin M → FreeGroup (Fin m),
    ∃ zO zL:Finset (Fin M) → Fin M → List (Fin m × Bool),
    ∃ zV:Fin M → Bool → List (Fin m × Bool),
    ∃ zK:Fin M → Bool → FreeGroup (Fin m),
    ∃ cost:Fin M → Bool → Bool → Bool → ℚ,
    ∃ z9:Fin M → Fin M → Prop,
    ∃ zU zR:Fin M → Bool → Prop,
    ∃ Zq:Fin M → Bool → Bool × Bool,
    ∃ Zw:Fin M → Bool → Finset (Fin M),∃ choice:ℕ → Bool,∃ j:Fin M,
      Ar79 m n s M A zH ZJ z8 zX zA zE
        z4 zS Zv Ze zj zD zO zL
        zV zK cost z9 zU zR Zq Zw choice ∧
      zfC = cost j (Zq j false).1 false (Zq j false).2 ∧
      ziz = cost j (Zq j true).1 true (Zq j true).2 ∧ bit = choice j.val ∧
      a = zE (Zw j true) j ∧
      positive = (zj (Zw j false) j).2.1 ∧
      negative = (zj (insert j (Zw j true)) j).2.1 ∧
      ∃ qP Qd qC qw middle:List (Fin m × Bool),
      ∃ cycles:ℕ,∃ p d₁ d₂ d₃ e:FreeGroup (Fin m),∃ tail:List (Fin m × Bool),
        Ar80 m n s M zH zX zA zj
          zE zD zO Zw j
          qP Qd qC qw middle cycles Iu Iv Fu Fv shifted
          u₀ v₀ c d p d₁ d₂ d₃ e tail ∧
        (let g9:Finset (List (Fin m × Bool)) :=
          {u₀,FreeGroup.invRev u₀,c ++ u₀,u₀ ++ d,
            FreeGroup.invRev u₀ ++ FreeGroup.invRev c,
            FreeGroup.invRev d ++ FreeGroup.invRev u₀}
         let gP:Finset (List (Fin m × Bool)) :=
          {v₀,FreeGroup.invRev v₀,FreeGroup.invRev c ++ v₀,v₀ ++ FreeGroup.invRev d,
            FreeGroup.invRev v₀ ++ c,d ++ FreeGroup.invRev v₀}
         ∃ key:ℕ ×ₗ List (Fin m ×ₗ Bool),
           IsLeast (↑(g9.image (fun w => toLex (w.length,w.map toLex)) ∆
             gP.image (fun w => toLex (w.length,w.map toLex))):Set _) key ∧
           (choice j.val = false ↔ key ∈ g9.image (fun w => toLex (w.length,w.map toLex))))
theorem Ar75.realizes:type_of% @Ar75.pf_realizes := @Ar75.pf_realizes
theorem Ar75.build:type_of% @Ar75.mk := @Ar75.mk
private structure Ar71 (m n s:ℕ) (A:FreeGroup (Fin m))
    (zfC ziz:ℚ) (bit:Bool)
    (zrp:List (Fin m × Bool)) (zkc zg5 origin:ℕ)
    (a shifted:FreeGroup (Fin m)) (positive negative:List (Fin m × Bool))
    (Iu Iv Fu Fv:ℕ) (u₀ v₀ c d:List (Fin m × Bool)):Prop where
  pf_circle:(a ^ n).toWord = zrp.rotate origin
  pf_realizes :
    ∃ (M:ℕ) (zH:Fin M → ℕ),
    ∃ ZJ:Fin M → List (Fin m × Bool),∃ z8:Fin M → FreeGroup (Fin m),
    ∃ zX:Finset (Fin M) → FreeGroup (Fin m),
    ∃ zA:Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool),
    ∃ zE:Finset (Fin M) → Fin M → FreeGroup (Fin m),
    ∃ z4 zS:Finset (Fin M) → Fin M → List (Fin m × Bool),
    ∃ Zv:Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool),
    ∃ Ze:Finset (Fin M) → Fin M → FreeGroup (Fin m),
    ∃ zj:Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool),
    ∃ zD:Finset (Fin M) → Fin M → FreeGroup (Fin m),
    ∃ zO zL:Finset (Fin M) → Fin M → List (Fin m × Bool),
    ∃ zV:Fin M → Bool → List (Fin m × Bool),
    ∃ zK:Fin M → Bool → FreeGroup (Fin m),
    ∃ cost:Fin M → Bool → Bool → Bool → ℚ,
    ∃ z9:Fin M → Fin M → Prop,
    ∃ zU zR:Fin M → Bool → Prop,
    ∃ Zq:Fin M → Bool → Bool × Bool,
    ∃ Zw:Fin M → Bool → Finset (Fin M),∃ choice:ℕ → Bool,∃ j:Fin M,
      Ar79 m n s M A zH ZJ z8 zX zA zE
        z4 zS Zv Ze zj zD zO zL
        zV zK cost z9 zU zR Zq Zw choice ∧
      zfC = cost j (Zq j false).1 false (Zq j false).2 ∧
      ziz = cost j (Zq j true).1 true (Zq j true).2 ∧ bit = choice j.val ∧
      a = zE (Zw j true) j ∧
      positive = (zj (Zw j false) j).2.1 ∧
      negative = (zj (insert j (Zw j true)) j).2.1 ∧
      ∃ qP Qd qC qw middle:List (Fin m × Bool),
      ∃ cycles:ℕ,∃ p d₁ d₂ d₃ e:FreeGroup (Fin m),∃ tail:List (Fin m × Bool),
        Ar80 m n s M zH zX zA zj
          zE zD zO Zw j
          qP Qd qC qw middle cycles Iu Iv Fu Fv shifted
          u₀ v₀ c d p d₁ d₂ d₃ e tail ∧
        Nat.ModEq (2 * zrp.length)
          (((zO (Zw j true) j).length + qC.length) + zkc + 2 * origin)
          (zg5 + ((zO (Zw j false) j).length + qP.length)) ∧
        (let g9:Finset (List (Fin m × Bool)) :=
          {u₀,FreeGroup.invRev u₀,c ++ u₀,u₀ ++ d,
            FreeGroup.invRev u₀ ++ FreeGroup.invRev c,
            FreeGroup.invRev d ++ FreeGroup.invRev u₀}
         let gP:Finset (List (Fin m × Bool)) :=
          {v₀,FreeGroup.invRev v₀,FreeGroup.invRev c ++ v₀,v₀ ++ FreeGroup.invRev d,
            FreeGroup.invRev v₀ ++ c,d ++ FreeGroup.invRev v₀}
         ∃ key:ℕ ×ₗ List (Fin m ×ₗ Bool),
           IsLeast (↑(g9.image (fun w => toLex (w.length,w.map toLex)) ∆
             gP.image (fun w => toLex (w.length,w.map toLex))):Set _) key ∧
           (choice j.val = false ↔ key ∈ g9.image (fun w => toLex (w.length,w.map toLex))))
theorem Ar71.circle:type_of% @Ar71.pf_circle := @Ar71.pf_circle
theorem Ar71.realizes:type_of% @Ar71.pf_realizes := @Ar71.pf_realizes
theorem Ar71.build:type_of% @Ar71.mk := @Ar71.mk
private structure Ar39 (m n s:ℕ)
    (F D z E:List (Fin m × Bool)):Prop where
  pf_word:F = D ++ z ++ E
  pf_left:∀ b:FreeGroup (Fin m),b ^ n ∈ rankRels n s →
    ¬(List.replicate 15 b.toWord).flatten <:+: D
  pf_right:∀ b:FreeGroup (Fin m),b ^ n ∈ rankRels n s →
    ¬(List.replicate 15 b.toWord).flatten <:+: E
  pf_periodic:z = [] ∨ ∃ b:FreeGroup (Fin m),∃ K:ℕ,
    b ^ n ∈ rankRels n s ∧ z <:+: (List.replicate K b.toWord).flatten
theorem Ar39.word:type_of% @Ar39.pf_word := @Ar39.pf_word
theorem Ar39.left:type_of% @Ar39.pf_left := @Ar39.pf_left
theorem Ar39.right:type_of% @Ar39.pf_right := @Ar39.pf_right
theorem Ar39.periodic:type_of% @Ar39.pf_periodic := @Ar39.pf_periodic
theorem Ar39.build:type_of% @Ar39.mk := @Ar39.mk
private structure Ar41 {m:ℕ} (n r:ℕ)
    (B A:FreeGroup (Fin m)) (X Y L u R:List (Fin m × Bool))
    (N:ℕ) (a:FreeGroup (Fin m)) (J:ℕ):Prop where
  pf_canonical:A ∈ canonicalWords n r
  pf_word:A.toWord = X ++ (List.replicate N B.toWord).flatten ++ Y
  pf_periods:15 ≤ N
  pf_maximal:Ar11 n (r + 1) A L u R
  pf_relator:a ^ n ∈ rankRels n (r + 1)
  pf_fractional:u <+: (List.replicate J a.toWord).flatten
  pf_large:((n:ℚ) - 138) * (a.toWord.length:ℚ) < (u.length:ℚ)
  pf_second_start:X.length + B.toWord.length ≤ L.length ∧
    L.length < X.length + 2 * B.toWord.length
  pf_interior_end:L.length + u.length < X.length + N * B.toWord.length
  pf_three_periods:u.length ≤ 3 * B.toWord.length
theorem Ar41.canonical:type_of% @Ar41.pf_canonical := @Ar41.pf_canonical
theorem Ar41.word:type_of% @Ar41.pf_word := @Ar41.pf_word
theorem Ar41.periods:type_of% @Ar41.pf_periods := @Ar41.pf_periods
theorem Ar41.maximal:type_of% @Ar41.pf_maximal := @Ar41.pf_maximal
theorem Ar41.relator:type_of% @Ar41.pf_relator := @Ar41.pf_relator
theorem Ar41.fractional:type_of% @Ar41.pf_fractional := @Ar41.pf_fractional
theorem Ar41.large:type_of% @Ar41.pf_large := @Ar41.pf_large
theorem Ar41.second_start:type_of% @Ar41.pf_second_start := @Ar41.pf_second_start
theorem Ar41.interior_end:type_of% @Ar41.pf_interior_end := @Ar41.pf_interior_end
theorem Ar41.three_periods:type_of% @Ar41.pf_three_periods := @Ar41.pf_three_periods
theorem Ar41.build:type_of% @Ar41.mk := @Ar41.mk
private noncomputable def Ar110 {m:ℕ} (n s:ℕ) (A:FreeGroup (Fin m)):ℚ := by
  classical
  exact if h:16 ≤ n ∧ 0 < s then
    (Finset.range (A.toWord.length + 1)).sup'
      (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero _))
      (fun k => ∑ p ∈ (bl750 n s h.1 h.2
        (FreeGroup.mk (A.toWord.rotate k)) 47 (by norm_num)).toFinset,
          (p.1.2.1.length:ℚ) / (p.2.toWord.length:ℚ))
  else 0
private structure Ar42 (m n r:ℕ) (hn:16 ≤ n)
    (U C D:FreeGroup (Fin m)):Prop where
  pf_periodic:∃ K M₀:ℕ,∃ W Z:FreeGroup (Fin m),
    ∀ M,M₀ ≤ M → (Ar108 n r (U ^ M)).toWord =
      W.toWord ++ (List.replicate (M - K) C.toWord).flatten ++ Z.toWord
  pf_paired_splicing:∀ k:ℕ,∃ j:ℕ,
    (∑ p ∈ (bl750 n (r + 1) hn
      (by omega) (FreeGroup.mk (C.toWord.rotate k)) 47 (by norm_num)).toFinset,
        (p.1.2.1.length:ℚ) / (p.2.toWord.length:ℚ)) + ((n:ℚ) - 556) ≤
    (∑ p ∈ (bl750 n (r + 1) hn
      (by omega) (FreeGroup.mk (D.toWord.rotate j)) 47 (by norm_num)).toFinset,
        (p.1.2.1.length:ℚ) / (p.2.toWord.length:ℚ))
theorem Ar42.periodic:type_of% @Ar42.pf_periodic := @Ar42.pf_periodic
theorem Ar42.paired_splicing:type_of% @Ar42.pf_paired_splicing := @Ar42.pf_paired_splicing
theorem Ar42.build:type_of% @Ar42.mk := @Ar42.mk
private structure Ar43 (m n r:ℕ) (hn:16 ≤ n)
    (U C D:FreeGroup (Fin m)):Prop where
  pf_periodic:∃ K M₀:ℕ,∃ W Z:FreeGroup (Fin m),
    ∀ M,M₀ ≤ M → (Ar108 n r (U ^ M)).toWord =
      W.toWord ++ (List.replicate (M - K) C.toWord).flatten ++ Z.toWord
  pf_paired_splicing:∀ k:ℕ,∃ j:ℕ,
    (∑ p ∈ (bl750 n (r + 1) hn
      (by omega) (FreeGroup.mk (C.toWord.rotate k)) 47 (by norm_num)).toFinset,
        (p.1.2.1.length:ℚ) / (p.2.toWord.length:ℚ)) + ((n:ℚ) - 556) ≤
    (∑ p ∈ (bl750 n (r + 1) hn
      (by omega) (FreeGroup.mk (D.toWord.rotate j)) 47 (by norm_num)).toFinset,
        (p.1.2.1.length:ℚ) / (p.2.toWord.length:ℚ))
theorem Ar43.periodic:type_of% @Ar43.pf_periodic := @Ar43.pf_periodic
theorem Ar43.paired_splicing:type_of% @Ar43.pf_paired_splicing := @Ar43.pf_paired_splicing
theorem Ar43.build:type_of% @Ar43.mk := @Ar43.mk
private structure Ar3 {α β:Type*}
    (C:Finset α) (D:Finset β) (Zn9:α → ℚ) (Zoa:β → ℚ)
    (credit:α → β → ℚ) (birth:α → ℚ) (loss:β → ℚ)
    (removed born:ℚ):Prop where
  pf_rows:∀ p ∈ C,Zn9 p ≤ (∑ q ∈ D,credit p q) + birth p
  pf_columns:∀ q ∈ D,(∑ p ∈ C,credit p q) + loss q ≤ Zoa q
  pf_removed:removed ≤ ∑ q ∈ D,loss q
  pf_born:(∑ p ∈ C,birth p) ≤ born
theorem Ar3.rows:type_of% @Ar3.pf_rows := @Ar3.pf_rows
theorem Ar3.columns:type_of% @Ar3.pf_columns := @Ar3.pf_columns
theorem Ar3.removed:type_of% @Ar3.pf_removed := @Ar3.pf_removed
theorem Ar3.born:type_of% @Ar3.pf_born := @Ar3.pf_born
theorem Ar3.build:type_of% @Ar3.mk := @Ar3.mk
end ART
namespace OMA.R_BoundedBurnsideProblem_bounded_burnside_problem_R2
def H1 : Prop := Set.Infinite {x:FreeGroup (Fin 2) |
  ∀ B:List (Fin 2 × Bool),B ≠ [] → ¬(List.replicate 3 B).flatten <:+: x.toWord}
def H2 : Prop :=
  StepNormalization.Normalization ∧ StepNormalization.Geometry ∧ StepNormalization.Powers
theorem main:H1 → H2 → type_of% @BoundedBurnsideProblem.bounded_burnside_problem := by
  intro binary stages
  exact StepManyWords.combine binary (StepCover.combine periodCover lengthBound
    (StepNormalization.combine stages.1 stages.2.1 stages.2.2))
end OMA.R_BoundedBurnsideProblem_bounded_burnside_problem_R2

/-
本组证明所用 BurnsideART 源码的许可证全文如下。
                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "{}"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright {yyyy} {name of copyright owner}

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

-/
