import OMAReductions.R_oeis_a202650_R1
open Set (finite_Iic)
open Multiset

namespace OMA.A202650Finite

private def partitions : ℕ → ℕ → ℕ → List (Multiset ℕ)
  | 0, _, _ => []
  | _ + 1, 0, _ => [0]
  | _ + 1, _ + 1, 0 => []
  | f + 1, n + 1, k + 1 =>
    if k ≤ n then
      (partitions f (n - k) (k + 1)).map (fun m => (k + 1) ::ₘ m) ++
        partitions f (n + 1) k
    else partitions f (n + 1) k

private def HasParts (n k : ℕ) (m : Multiset ℕ) : Prop :=
  m.sum = n ∧ ∀ x ∈ m, 0 < x ∧ x ≤ k

private theorem mem_partitions {f n k : ℕ} (hf : n + k < f) (m : Multiset ℕ) :
    m ∈ partitions f n k ↔ HasParts n k m := by
  induction f generalizing n k m with
  | zero => omega
  | succ f ih =>
    cases n with
    | zero =>
      simp only [partitions, List.mem_singleton]
      constructor
      · rintro rfl
        simp [HasParts]
      · intro ⟨hs, hp⟩
        apply eq_zero_of_forall_notMem
        intro x hx
        have h := le_sum_of_mem hx
        have := (hp x hx).1
        omega
    | succ n =>
      cases k with
      | zero =>
        simp only [partitions, List.not_mem_nil, false_iff]
        intro ⟨hs, hp⟩
        have hm : m = 0 := eq_zero_of_forall_notMem fun x hx => by
          have := hp x hx
          omega
        simp [hm] at hs
      | succ k =>
        have hskip : n + 1 + k < f := by omega
        rw [partitions]
        split
        · rename_i hkn
          have htake : n - k + (k + 1) < f := by omega
          simp only [List.mem_append, List.mem_map, ih hskip, ih htake]
          constructor
          · rintro (⟨a, ⟨hs, hp⟩, rfl⟩ | ⟨hs, hp⟩)
            · refine ⟨by rw [sum_cons, hs]; omega, ?_⟩
              intro x hx
              rcases mem_cons.1 hx with rfl | hx
              · omega
              · exact hp x hx
            · exact ⟨hs, fun x hx => ⟨(hp x hx).1, (hp x hx).2.step⟩⟩
          · intro ⟨hs, hp⟩
            by_cases hmem : k + 1 ∈ m
            · left
              have he := cons_erase hmem
              refine ⟨m.erase (k + 1), ⟨?_, ?_⟩, he⟩
              · have hsum := congrArg Multiset.sum he
                rw [sum_cons, hs] at hsum
                omega
              · intro x hx
                exact hp x (he ▸ mem_cons_of_mem hx)
            · right
              refine ⟨hs, fun x hx => ⟨(hp x hx).1, ?_⟩⟩
              have := (hp x hx).2
              by_contra ht
              have he : x = k + 1 := by omega
              exact hmem (he ▸ hx)
        · rename_i hkn
          rw [ih hskip]
          constructor
          · exact fun ⟨hs, hp⟩ => ⟨hs, fun x hx => ⟨(hp x hx).1, (hp x hx).2.step⟩⟩
          · intro ⟨hs, hp⟩
            refine ⟨hs, fun x hx => ⟨(hp x hx).1, ?_⟩⟩
            have := le_sum_of_mem hx
            omega

private theorem partitions_nodup {f n k : ℕ} (hf : n + k < f) :
    (partitions f n k).Nodup := by
  induction f generalizing n k with
  | zero => omega
  | succ f ih =>
    cases n with
    | zero => simp [partitions]
    | succ n =>
      cases k with
      | zero => simp [partitions]
      | succ k =>
        have hskip : n + 1 + k < f := by omega
        rw [partitions]
        split
        · rename_i hkn
          have htake : n - k + (k + 1) < f := by omega
          rw [List.nodup_append']
          refine ⟨(ih htake).map (fun _ _ h => (cons_inj_right _).1 h), ih hskip, ?_⟩
          intro m hm hm'
          obtain ⟨a, _, rfl⟩ := List.mem_map.1 hm
          have h := (mem_partitions hskip _).1 hm'
          have := (h.2 (k + 1) (mem_cons_self _ _)).2
          omega
        · exact ih hskip

private def partCount (n : ℕ) : ℕ := (partitions (2*n+1) n n).length

private theorem partition_card (n : ℕ) : Fintype.card (Nat.Partition n) = partCount n := by
  let choices : Finset (Multiset ℕ) :=
    ⟨↑(partitions (2*n+1) n n), partitions_nodup (by omega)⟩
  have hm (m : Multiset ℕ) : m ∈ choices ↔ HasParts n n m := by
    exact mem_partitions (by omega) m
  let e : Nat.Partition n ≃ ↥choices :=
    { toFun := fun p => ⟨p.parts, (hm _).2 ⟨p.parts_sum,
          fun _ hx => ⟨p.parts_pos hx, p.le_of_mem_parts hx⟩⟩⟩
      invFun := fun m => ⟨m.val, fun hx => ((hm _).1 m.property).2 _ hx |>.1,
          ((hm _).1 m.property).1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_coe]
  rfl


open OMA.S_oeis_a202650

/-- Distinguish partitions by their sole part greater than one. -/
private theorem partition_bound (m : ℕ) : m - 1 ≤ p m := by
  let f (i : Fin (m - 1)) : Nat.Partition m :=
    ⟨(i.val + 2) ::ₘ replicate (m - (i.val + 2)) 1,
      by
        intro j hj
        rcases mem_cons.1 hj with rfl | hj
        · omega
        · obtain ⟨_, rfl⟩ := mem_replicate.1 hj
          decide,
      by
        rw [sum_cons, sum_replicate]
        simp only [smul_eq_mul, mul_one]
        have := i.isLt
        omega⟩
  have hf : Function.Injective f := by
    intro i j h
    apply Fin.ext
    have hm : i.val + 2 ∈ (f i).parts := by
      change i.val + 2 ∈ (i.val + 2) ::ₘ replicate (m - (i.val + 2)) 1
      exact mem_cons_self _ _
    rw [h] at hm
    change i.val + 2 ∈ (j.val + 2) ::ₘ replicate (m - (j.val + 2)) 1 at hm
    rcases mem_cons.1 hm with hm | hm
    · omega
    · obtain ⟨_, he⟩ := mem_replicate.1 hm
      omega
  simpa only [Fintype.card_fin, p] using Fintype.card_le_of_injective f hf

private theorem finite_representations (n : ℕ) :
    {t : ℕ × ℕ × ℕ | P n t.1 t.2.1 t.2.2}.Finite := by
  refine ((finite_Iic n).prod ((finite_Iic (n + 1)).prod
    (finite_Iic (n + 1)))).subset ?_
  rintro ⟨r,k,m⟩ (⟨_, _, hkm, hs⟩ : P n r k m)
  have h := partition_bound m
  change r ≤ n ∧ k ≤ n + 1 ∧ m ≤ n + 1
  omega

private def small (x : ℕ) : ℕ := [1,1,2,3,5,7,11,15,22,30,42].getD x 0

private theorem p_eq_small {x : ℕ} (hx : x < 11) : p x = small x := by
  rw [p, partition_card]
  exact (by decide : ∀ i : Fin 11, partCount i.val = small i.val) ⟨x, hx⟩

private def dataK (data i : ℕ) : ℕ := (data >>> (8 * i)) % 16
private def dataM (data i : ℕ) : ℕ := (data >>> (8 * i + 4)) % 16

private def ValidSmall (n k m : ℕ) : Prop :=
  0 < k ∧ k ≤ m ∧ m < 11 ∧ small k + small m ≤ n ∧
    let r := n - (small k + small m)
    2 ≤ r ∧ r.minFac = r

private instance (n k m : ℕ) : Decidable (ValidSmall n k m) := by
  unfold ValidSmall
  infer_instance

private theorem block {first width data : ℕ}
    (h : ∀ i : Fin width, ValidSmall (first + i.val) (dataK data i.val) (dataM data i.val))
    (n : ℕ) (hl : first ≤ n) (hu : n < first + width) : 0 < a n := by
  let i : Fin width := ⟨n - first, by omega⟩
  obtain ⟨hk, hkm, hm, hs, hp⟩ := h i
  have he : first + i.val = n := by dsimp [i]; omega
  rw [he] at hs hp
  refine (Set.ncard_pos (finite_representations n)).2
    ⟨⟨n - (small (dataK data i.val) + small (dataM data i.val)),
      dataK data i.val, dataM data i.val⟩, Nat.prime_def_minFac.2 hp, hk, hkm, ?_⟩
  rw [p_eq_small (lt_of_le_of_lt hkm hm), p_eq_small hm]
  omega

/- The low nibble gives the first partition index, and the high nibble the second. -/

private def block0 := block (first := 4) (width := 128)
    (data := 0x2221118355625472445243423332222111322221112111322221112111322221115243423332222111423332222111322221114233322221112111322221114233322221112111423332222111423332222111322221112111322221114233322221112111423332222111322221112111322221112111322221112111211111) (by decide +kernel)

private def block1 := block (first := 132) (width := 128)
    (data := 0x1142333222211162445243423332222111211142333222211132222111211132222111625481445243423332222111625462445243423332222111211132222111211162445243423332222111211142333222211142333222211132222111423332222111423332222111211162445243423332222111211142333222211132) (by decide +kernel)

private def block2 := block (first := 260) (width := 128)
    (data := 0x2221113222211142333222211142333222211152434233322221114233322221113222211121117244524342333222211142333222211183556254724452434233322221113222211121113222211183556254814452434233322221116244524342333222211121113222211142333222211121114233322221114233322221) (by decide +kernel)

private def block3 := block (first := 388) (width := 128)
    (data := 0x3332222111423332222111322221115243423332222111322221115243423332222111625472445243423332222111322221112111322221115243423332222111423332222111322221114233322221112111624452434233322221112111814452434233322221115243423332222111322221115243423332222111423332) (by decide +kernel)

private def block4 := block (first := 516) (width := 128)
    (data := 0x1181445243423332222111625462445243423332222111211132222111423332222111423332222111211142333222211142333222211172445243423332222111423332222111211142333222211142333222211172445243423332222111423332222111866572647255625462445243423332222111211162547244524342) (by decide +kernel)

private def block5 := block (first := 644) (width := 128)
    (data := 0x1152434233322221113222211142333222211152434233322221113222211142333222211142333222211152434233322221118544524342333222211152434233322221118344524342333222211152434233322221114233322221113222211162546244524342333222211121114233322221114233322221113222211121) (by decide +kernel)

private def block6 := block (first := 772) (width := 128)
    (data := 0x5472445243423332222111322221112111322221118355625472445243423332222111322221112111322221118355625481445243423332222111624452434233322221112111322221112111624452434233322221112111625494445243423332222111834452434233322221118455625481445243423332222111322221) (by decide +kernel)

private def block7 := block (first := 900) (width := 128)
    (data := 0x3332222111211142333222211132222111625472445243423332222111423332222111524342333222211142333222211142333222211132222111845562547244524342333222211142333222211142333222211132222111524342333222211181445243423332222111524342333222211132222111837481657264835562) (by decide +kernel)

private def block8 := block (first := 1028) (width := 128)
    (data := 0x1121118166847483657264845562547244524342333222211142333222211142333222211152434233322221114233322221114233322221113222211121113222211183657264815562547244524342333222211142333222211121116244524342333222211121117244524342333222211142333222211121116244524342) (by decide +kernel)

private def block9 := block (first := 1156) (width := 128)
    (data := 0x2221112111856572648355625486445243423332222111814452434233322221116254724452434233322221114233322221112111423332222111423332222111322221116254834452434233322221115243423332222111423332222111423332222111854452434233322221115243423332222111624452434233322221) (by decide +kernel)

private def block10 := block (first := 1284) (width := 128)
    (data := 0x1185445243423332222111846572648155625483445243423332222111524342333222211142333222211142333222211194998692877785988476837781668474836572648155625472445243423332222111423332222111211162547244524342333222211132222111211132222111423332222111211142333222211132) (by decide +kernel)

private def block11 := block (first := 1412) (width := 128)
    (data := 0x4342333222211152434233322221116254814452434233322221116254724452434233322221114233322221113222211121113222211121118144524342333222211162547244524342333222211142333222211121113222211152434233322221114233322221113222211121113222211183556254a44452434233322221) (by decide +kernel)

private def block12 := block (first := 1540) (width := 128)
    (data := 0x2221114233322221118774856572648355625484445243423332222111724452434233322221114233322221112111423332222111322221112111423332222111322221118455625481445243423332222111322221115243423332222111322221115243423332222111423332222111322221114233322221116254914452) (by decide +kernel)

private def block13 := block (first := 1668) (width := 128)
    (data := 0x3332222111211132222111423332222111836572648455625472445243423332222111423332222111423332222111423332222111524342333222211162445243423332222111211162548144524342333222211162445243423332222111211132222111837681668166836572647255625462445243423332222111211132) (by decide +kernel)

private def block14 := block (first := 1796) (width := 128)
    (data := 0x4452434233322221114233322221114233322221116254814452434233322221116244524342333222211121113222211121113222211142333222211191556254844452434233322221117264815562549144524342333222211152434233322221116254864452434233322221118144524342333222211162546244524342) (by decide +kernel)

private def block15 := block (first := 1924) (width := 128)
    (data := 0x5481445243423332222111624452434233322221112111724452434233322221114233322221115243423332222111322221112111322221114233322221115243423332222111423332222111816681668765726472556254624452434233322221112111726472556254624452434233322221112111836572648455625472) (by decide +kernel)

private def block16 := block (first := 2052) (width := 128)
    (data := 0x6572648155625485445243423332222111524342333222211162445243423332222111211132222111423332222111211172647255625462445243423332222111211162548144524342333222211162445243423332222111211132222111211162547244524342333222211142333222211183445243423332222111835562) (by decide +kernel)

private def block17 := block (first := 2180) (width := 128)
    (data := 0x4452434233322221113222211142333222211142333222211152434233322221113222211121117264815562548144524342333222211152434233322221113222211121117264815562548344524342333222211152434233322221114233322221113222211183828166a47487657264865562548544524342333222211184) (by decide +kernel)

private def block18 := block (first := 2308) (width := 128)
    (data := 0x5472445243423332222111423332222111423332222111625472445243423332222111423332222111322221114233322221112111322221114233322221118355625472445243423332222111423332222111322221114233322221112111423332222111816681668665726472556254624452434233322221112111625484) (by decide +kernel)

private def block19 := block (first := 2436) (width := 128)
    (data := 0x3332222111423332222111211142333222211132222111524342333222211185445243423332222111976572649655625487445243423332222111847683828166837481657264835562548544524342333222211132222111423332222111524342333222211162547244524342333222211142333222211132222111845562) (by decide +kernel)

private def block20 := block (first := 2564) (width := 128)
    (data := 0x1121113222211142333222211142333222211152434233322221113222211121118344524342333222211184556254814452434233322221116254814452434233322221113222211152434233322221117264725562546244524342333222211121116254864452434233322221118166847483657264815562547244524342) (by decide +kernel)

private def block21 := block (first := 2692) (width := 128)
    (data := 0x6472556254624452434233322221112111322221114233322221112111625494445243423332222111834452434233322221118455625481445243423332222111322221115243423332222111624452434233322221112111724452434233322221114233322221112111322221115243423332222111423332222111322221) (by decide +kernel)

private def block22 := block (first := 2820) (width := 128)
    (data := 0x4342333222211162548544524342333222211183445243423332222111524342333222211142333222211142333222211187445243423332222111524342333222211181657264835562548544524342333222211132222111423332222111524342333222211142333222211132222111865562548444524342333222211172) (by decide +kernel)

private def block23 := block (first := 2948) (width := 53)
    (data := 0x8577847683768166816684657264725562546244524342333222211121114233322221114233322221113222211184556254814452) (by decide +kernel)

private theorem bk {A W n : ℕ} (h : ∀ n, A ≤ n → n < A + W → 0 < a n) (h1 : A ≤ n := by omega)
    (h2 : n < A + W := by omega) : 0 < a n := h n h1 h2

theorem checked (n : ℕ) (hlo : 4 ≤ n) (hhi : n ≤ 3000) : 0 < a n := by
  obtain ⟨k, r, hr, rfl⟩ : ∃ k r, r < 128 ∧ n = 128 * k + r + 4 := ⟨(n - 4) / 128, (n - 4) % 128, by omega, by omega⟩
  have : k < 24 := by omega
  interval_cases k
  exacts [bk block0, bk block1, bk block2, bk block3, bk block4, bk block5, bk block6, bk block7, bk block8, bk block9, bk block10, bk block11, bk block12, bk block13, bk block14, bk block15, bk block16, bk block17, bk block18, bk block19, bk block20, bk block21, bk block22, bk block23]

end OMA.A202650Finite

theorem OMA.solution : OMA.R_oeis_a202650_R1.H1 := by
  intro n hlo hhi
  exact OMA.A202650Finite.checked n (by omega) hhi
