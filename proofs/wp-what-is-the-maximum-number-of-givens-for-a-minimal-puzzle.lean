import OMAStatements.S_wp_what_is_the_maximum_number_of_givens_for_a_minimal_puzzle
import Mathlib

/-! A minimal Sudoku with forty givens, found by the plus1 program (dobrichev, enjoysudoku forum,
High clue tamagotchis thread, March 2014). Uniqueness is certified by a search tree whose branch
cells were chosen by minimum remaining values; a Boolean checker, proved sound below, replays it.
For each removed clue a second completion is given explicitly. Boards are encoded as natural
numbers, four bits per cell, holding the digit plus one. -/

namespace OMA.S_wp_what_is_the_maximum_number_of_givens_for_a_minimal_puzzle
namespace Cert

def nib (N i : Nat) : Nat := (N >>> (4 * i)) % 16

def boardOf (N : Nat) : Board := fun i => ⟨(nib N i.val + 8) % 9, Nat.mod_lt _ (by decide)⟩

/-- A partial board: `0` is an empty cell, `v + 1` is the digit `v`. -/
def agreeP (g : Fin 81 → Nat) (b : Board) : Prop := ∀ i, g i ≠ 0 → (b i).val + 1 = g i

def conflict (g : Fin 81 → Nat) (k : Cell) (d : Digit) : Bool :=
  (List.finRange 81).any fun j => peer k j && g j == d.val + 1

/-- Replay one subtree of the preorder stream: `0` is a full board, `k + 1` branches on cell `k`
over the digits not excluded by a peer, each surviving digit followed by its subtree. -/
def loopD (rec : List Nat → (Fin 81 → Nat) → Option (List Nat)) (g : Fin 81 → Nat) (k : Cell) :
    List (Fin 9) → List Nat → Option (List Nat)
  | [], r => some r
  | d :: ds, r =>
    if conflict g k d then loopD rec g k ds r else
      match rec r (Function.update g k (d.val + 1)) with
      | some r' => loopD rec g k ds r'
      | none => none

def chkL (b0 : Board) : Nat → List Nat → (Fin 81 → Nat) → Option (List Nat)
  | 0, _, _ => none
  | _ + 1, [], _ => none
  | _ + 1, 0 :: r, g =>
    if (List.finRange 81).all (fun i => g i == (b0 i).val + 1) then some r else none
  | f + 1, (k + 1) :: r, g =>
    if h : k < 81 then
      if g ⟨k, h⟩ == 0 then loopD (chkL b0 f) g ⟨k, h⟩ (List.finRange 9) r else none
    else none

theorem loopD_sound (b0 : Board) (rec : List Nat → (Fin 81 → Nat) → Option (List Nat))
    (hrec : ∀ s g r, rec s g = some r → ∀ b : Board, valid b → agreeP g b → b = b0)
    (g : Fin 81 → Nat) (k : Cell) :
    ∀ (ds : List (Fin 9)) (r r' : List Nat), loopD rec g k ds r = some r' →
      ∀ b : Board, valid b → agreeP g b → b k ∈ ds → b = b0 := by
  intro ds
  induction ds with
  | nil => intro _ _ _ _ _ _ h; simp at h
  | cons d ds ih =>
    intro r r' h b hv hb hmem
    unfold loopD at h
    by_cases hc : conflict g k d = true
    · rw [if_pos hc] at h
      rcases List.mem_cons.mp hmem with he | he
      · exfalso
        obtain ⟨j, _, hj⟩ := List.any_eq_true.mp hc
        simp only [Bool.and_eq_true, beq_iff_eq] at hj
        have hbj := hb j (by omega)
        exact hv k j hj.1 (Fin.ext (by rw [he]; omega))
      · exact ih r r' h b hv hb he
    · rw [if_neg hc] at h
      split at h
      · rename_i r2 hr2
        rcases List.mem_cons.mp hmem with he | he
        · refine hrec _ _ _ hr2 b hv ?_
          intro i hi
          by_cases hik : i = k
          · subst hik; simp [he]
          · rw [Function.update_of_ne hik] at hi ⊢
            exact hb i hi
        · exact ih r2 r' h b hv hb he
      · cases h

theorem chkL_sound (b0 : Board) : ∀ (f : Nat) (s : List Nat) (g : Fin 81 → Nat) (r : List Nat),
    chkL b0 f s g = some r → ∀ b : Board, valid b → agreeP g b → b = b0 := by
  intro f
  induction f with
  | zero => intro s g r h; simp [chkL] at h
  | succ f ih =>
    intro s g r h b hv hb
    match s, h with
    | [], h => simp [chkL] at h
    | 0 :: s', h =>
      simp only [chkL] at h
      split at h
      · rename_i hall
        funext i
        have hi := List.all_eq_true.mp hall i (List.mem_finRange i)
        have he : g i = (b0 i).val + 1 := beq_iff_eq.mp hi
        have h2 := hb i (by omega)
        exact Fin.ext (by omega)
      · cases h
    | (k + 1) :: s', h =>
      simp only [chkL] at h
      split at h
      · rename_i hk
        split at h
        · exact loopD_sound b0 (chkL b0 f) ih g ⟨k, hk⟩ _ _ _ h b hv hb (List.mem_finRange _)
        · cases h
      · cases h

/-- Cell `t` of unit `u`: rows `0..8`, columns `9..17`, boxes `18..26`. -/
def cellOf (u t : Nat) : Nat :=
  if u < 9 then 9 * u + t
  else if u < 18 then 9 * t + (u - 9)
  else ((u - 18) / 3 * 3 + t / 3) * 9 + (u - 18) % 3 * 3 + t % 3

def validB (b : Board) : Bool :=
  (List.range 27).all fun u => (List.range 9).all fun t => (List.range 9).all fun s =>
    t == s || (if h : cellOf u t < 81 ∧ cellOf u s < 81 then
      decide (b ⟨cellOf u t, h.1⟩ ≠ b ⟨cellOf u s, h.2⟩) else false)

theorem peer_unit (i j : Cell) (h : peer i j = true) :
    ∃ u t s, u < 27 ∧ t < 9 ∧ s < 9 ∧ t ≠ s ∧ cellOf u t = i.val ∧ cellOf u s = j.val := by
  have hi := i.isLt
  have hj := j.isLt
  simp only [peer, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at h
  obtain ⟨hne, (hr | hc) | ⟨hb1, hb2⟩⟩ := h
  · refine ⟨i.val / 9, i.val % 9, j.val % 9, by omega, by omega, by omega, ?_, ?_, ?_⟩
    · intro e; exact hne (Fin.ext (by omega))
    · simp only [cellOf]; split <;> omega
    · simp only [cellOf]; split <;> omega
  · refine ⟨9 + i.val % 9, i.val / 9, j.val / 9, by omega, by omega, by omega, ?_, ?_, ?_⟩
    · intro e; exact hne (Fin.ext (by omega))
    · simp only [cellOf]; split <;> [omega; (split <;> omega)]
    · simp only [cellOf]; split <;> [omega; (split <;> omega)]
  · refine ⟨18 + i.val / 27 * 3 + i.val % 9 / 3, i.val / 9 % 3 * 3 + i.val % 3,
      j.val / 9 % 3 * 3 + j.val % 3, by omega, by omega, by omega, ?_, ?_, ?_⟩
    · intro e; exact hne (Fin.ext (by omega))
    · simp only [cellOf]; split <;> [omega; (split <;> omega)]
    · simp only [cellOf]; split <;> [omega; (split <;> omega)]

theorem validB_sound (b : Board) (h : validB b = true) : valid b := by
  intro i j hp
  obtain ⟨u, t, s, hu, ht, hs, hts, hti, hsj⟩ := peer_unit i j hp
  have h1 := List.all_eq_true.mp h u (List.mem_range.mpr hu)
  have h2 := List.all_eq_true.mp h1 t (List.mem_range.mpr ht)
  have h3 := List.all_eq_true.mp h2 s (List.mem_range.mpr hs)
  have hts' : (t == s) = false := by simpa using hts
  rw [hts', Bool.false_or] at h3
  have hc : cellOf u t < 81 ∧ cellOf u s < 81 := ⟨hti ▸ i.isLt, hsj ▸ j.isLt⟩
  rw [dif_pos hc] at h3
  have hne := of_decide_eq_true h3
  have ei : (⟨cellOf u t, hc.1⟩ : Cell) = i := Fin.ext hti
  have ej : (⟨cellOf u s, hc.2⟩ : Cell) = j := Fin.ext hsj
  rwa [ei, ej] at hne

def agreesB (gs : List Clue) (b : Board) : Bool := gs.all fun c => decide (b c.1 = c.2)

theorem agreesB_sound (gs : List Clue) (b : Board) (h : agreesB gs b = true) : agrees gs b := by
  intro c hc
  exact of_decide_eq_true (List.all_eq_true.mp h c hc)

def diffB (x y : Board) : Bool := (List.finRange 81).any fun i => decide (x i ≠ y i)

theorem diffB_sound (x y : Board) (h : diffB x y = true) : x ≠ y := by
  intro hxy
  obtain ⟨i, _, hi⟩ := List.any_eq_true.mp h
  exact of_decide_eq_true hi (by rw [hxy])


def puz : Nat := 10865322641937538205148209426598992711246684457605608990421907020910377902950150320308444679110656

def solN : Nat := 10865330861826216767390366871900444028530058477098282691974003633533224358100283248935380437862005

def givens40 : List Clue := [(10, 0), (11, 1), (13, 2), (14, 3), (15, 4), (16, 5), (17, 6), (19, 2), (20, 3), (21, 4), (23, 5), (24, 0), (25, 7), (26, 1), (29, 0), (31, 4), (32, 7), (33, 1), (35, 5), (38, 7), (39, 5), (44, 0), (46, 1), (50, 6), (52, 4), (56, 2), (57, 6), (59, 4), (61, 1), (62, 7), (64, 7), (67, 5), (69, 6), (72, 1), (74, 6), (76, 7), (77, 2), (78, 5), (79, 0), (80, 4)]

def cert : List Nat := [10, 13, 23, 19, 76, 31, 49, 67, 4, 74, 66, 3, 48, 50, 54, 46, 52, 1, 2, 29, 28, 35, 37, 38, 43, 44, 56, 61, 7, 8, 9, 59, 5, 6, 41, 42, 55, 64, 69, 71, 72, 0, 2, 28, 29, 38, 13, 19, 23, 2, 3, 1, 48, 66, 4, 6, 5, 42, 69, 59, 41, 50, 61, 56, 55, 64, 28, 31, 29, 35, 37, 38, 43, 7, 8, 71, 6, 5, 28, 29, 31, 35, 37, 38, 42, 41, 46, 50, 59, 38, 37, 41, 42, 31, 35, 43, 44, 46, 50, 49, 54, 52, 59, 55, 61, 7, 8, 9, 56, 64, 71, 29, 38, 3, 1, 66, 48, 56, 74]

def g0 : Fin 81 → Nat := fun i => nib puz i.val

def b0 : Board := boardOf solN

def g0_from : ∀ i : Fin 81, g0 i ≠ 0 → ∃ c ∈ givens40, c.1 = i ∧ c.2.val + 1 = g0 i := by
  decide +kernel

theorem agree0 (b : Board) (h : agrees givens40 b) : agreeP g0 b := by
  intro i hi
  obtain ⟨c, hc, h1, h2⟩ := g0_from i hi
  have hb := h c hc
  rw [h1] at hb
  rw [hb, h2]

def cert_ok : (chkL b0 200 cert g0).isSome = true := by decide +kernel

def b0_valid : validB b0 = true := by decide +kernel

def b0_agrees : agreesB givens40 b0 = true := by decide +kernel

def okAlt (c : Clue) (N : Nat) : Bool :=
  validB (boardOf N) && agreesB (givens40.erase c) (boardOf N) && diffB (boardOf N) b0

theorem of_okAlt (c : Clue) (N : Nat) (h : okAlt c N = true) :
    ∃ x y : Board, x ≠ y ∧ solves (givens40.erase c) x ∧ solves (givens40.erase c) y := by
  simp only [okAlt, Bool.and_eq_true] at h
  obtain ⟨⟨hv, ha⟩, hd⟩ := h
  refine ⟨boardOf N, b0, diffB_sound _ _ hd, ⟨validB_sound _ hv, agreesB_sound _ _ ha⟩,
    ⟨validB_sound _ b0_valid, ?_⟩⟩
  intro c' hc'
  exact agreesB_sound _ _ b0_agrees c' (List.mem_of_mem_erase hc')

def ok0 : okAlt (10, 0) 10865341007220178818692880852988421191416609896747501206875513674997881824961286108801501682435605 = true := by decide +kernel

def ok1 : okAlt (11, 1) 10865330861826163855037268987888623904781519832535667787834401394990466489200197514368672855458405 = true := by decide +kernel

def ok2 : okAlt (13, 2) 10865341007191038792691240605803576213357139021211235219925620596785796872979551459191793729504630 = true := by decide +kernel

def ok3 : okAlt (14, 3) 10865341007191038792691240605803543303868592866618772296882432284410449157684135844507719752058230 = true := by decide +kernel

def ok4 : okAlt (15, 4) 10865330861981569570387245381250869061790610642370971955587955165427332803267844965397531230082680 = true := by decide +kernel

def ok5 : okAlt (16, 5) 10865341007191038792691240605803576213175101538236022939965778209850883257910798953093297379349880 = true := by decide +kernel

def ok6 : okAlt (17, 6) 10865330861806729370086929764868117490176493907100158284991615329020465386680316670431716718024280 = true := by decide +kernel

def ok7 : okAlt (19, 2) 10865330861826163855037268987891783273532748907225367064619199672913774168170273428979858525333080 = true := by decide +kernel

def ok8 : okAlt (20, 3) 10865330861806729368241493342648423535992042887313026270441574985595819194535589790502048946554230 = true := by decide +kernel

def ok9 : okAlt (21, 4) 10865330861826216767390366871900444028530058477098282691974003633533224435452646238058762780956280 = true := by decide +kernel

def ok10 : okAlt (23, 5) 10865341007191038792691240605803576213175101538236022939965778209850898113177047937975973065135480 = true := by decide +kernel

def ok11 : okAlt (24, 0) 10865330861806729370086929764868150400555205460888990470875421322123791892345586403084808560806230 = true := by decide +kernel

def ok12 : okAlt (25, 7) 10865341007220178826074626541867368141777454327447825329902227508573077852282859835536764818298230 = true := by decide +kernel

def ok13 : okAlt (26, 1) 10865330861826216767390366871897284659778829402408582746166849399833197753133068998687819359029605 = true := by decide +kernel

def ok14 : okAlt (29, 0) 10865330861797076726625235246957784133795800668612245475442042786556140825551349370319388087059830 = true := by decide +kernel

def ok15 : okAlt (31, 4) 10865330861826216767390366871900444028530058489065058811889143578844108931529957929706204867757655 = true := by decide +kernel

def ok16 : okAlt (32, 7) 10865330861806729370086929764868117490176493907100157615969598326240696294155768666252436605900405 = true := by decide +kernel

def ok17 : okAlt (33, 1) 10865330861806736928994515176869354740890395271791459526756043764034775730932694388382137410815605 = true := by decide +kernel

def ok18 : okAlt (35, 5) 10865330861806729370086929764868130654501694562991868949047483612266193500578726354428943346534005 = true := by decide +kernel

def ok19 : okAlt (38, 7) 10865330861826216767390366871900443926187799465984653728278514038205559708498243880188423529727605 = true := by decide +kernel

def ok20 : okAlt (39, 5) 10865330861981577129294830793252106312523338705427835434507929526119567334719933741750439732479605 = true := by decide +kernel

def ok21 : okAlt (44, 0) 10865330861826216767390366871900430864506154314421669055391588139422447054036805727289060316616280 = true := by decide +kernel

def ok22 : okAlt (46, 1) 10865330861797023821653883051824838557997794919173359303163279791043089605914993761450659558139480 = true := by decide +kernel

def ok23 : okAlt (50, 6) 10865330861797076734006980935836658672618161811129377837927479883750866649585681553586356552341080 = true := by decide +kernel

def ok24 : okAlt (52, 4) 10865341007220178826074626541867330295172248224850930117734563893003598451916148821768404633851480 = true := by decide +kernel

def ok25 : okAlt (56, 2) 10865330861983512235581359493535441018911381717240718023299168444870456586540910495545115979908455 = true := by decide +kernel

def ok26 : okAlt (57, 6) 10865330861797076734006980974658981882354109614406699863159284823207394257231497766403765003515480 = true := by decide +kernel

def ok27 : okAlt (59, 4) 10865341007191069146863733168798055651100790815502327492642296231895389099133496063171092176901480 = true := by decide +kernel

def ok28 : okAlt (61, 1) 10865330861793191366601654709211232213090112164772181772829449168366445307939395522839492414613080 = true := by decide +kernel

def ok29 : okAlt (62, 7) 10865330861981569570385443197244821309581055945887742027207800541444233780520088581642161485874805 = true := by decide +kernel

def ok30 : okAlt (64, 7) 10865341007191038792365575354823624413540032573812700725195581038136147659167629404396706194724230 = true := by decide +kernel

def ok31 : okAlt (67, 5) 10865330861826157483722298850619821139563181971073450172693435694520200676035782916766207225988455 = true := by decide +kernel

def ok32 : okAlt (69, 6) 10865330861988854578733091865266810462211716205000288911661704720800200482561239955626820473292405 = true := by decide +kernel

def ok33 : okAlt (72, 1) 10865326788748910541602229800849141043061395191353119443875325917782896986775679332414696390297205 = true := by decide +kernel

def ok34 : okAlt (74, 6) 10865331100521882846784517999451629511029208727066873902427354390480003708802156164425550657587030 = true := by decide +kernel

def ok35 : okAlt (76, 7) 10865371562730683809982534632488902353847517310415385600929282558369010481065449780257155132691830 = true := by decide +kernel

def ok36 : okAlt (77, 2) 10868457672263970589786617263770594999039126644882849920903233830334107357693932141226660282336630 = true := by decide +kernel

def ok37 : okAlt (78, 5) 10890361936002698850402043207130707951574469543282820472483526537510531871098897133804441911264630 = true := by decide +kernel

def ok38 : okAlt (79, 0) 11265822319918490364342822550630545979428846935370950154271038316329599830161288896107219902432855 = true := by decide +kernel

def ok39 : okAlt (80, 4) 8729353979287530876318764678561307203229311828672262999686389139547096318942696311751960195179880 = true := by decide +kernel

theorem givens_len : givens40.length = 40 := by decide

def givens_nodup : (givens40.map Prod.fst).Nodup := by decide +kernel

end Cert
end OMA.S_wp_what_is_the_maximum_number_of_givens_for_a_minimal_puzzle

open OMA.S_wp_what_is_the_maximum_number_of_givens_for_a_minimal_puzzle
open OMA.S_wp_what_is_the_maximum_number_of_givens_for_a_minimal_puzzle.Cert in
theorem OMA.solution :
    type_of% @OMA.S_wp_what_is_the_maximum_number_of_givens_for_a_minimal_puzzle.main := by
  refine ⟨givens40, givens_len, givens_nodup, ⟨b0, ⟨validB_sound _ b0_valid,
    agreesB_sound _ _ b0_agrees⟩, fun b hb => ?_⟩, ?_⟩
  · obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp cert_ok
    exact chkL_sound b0 200 cert g0 r hr b hb.1 (agree0 b hb.2)
  intro c hc
  simp only [givens40, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact of_okAlt _ _ ok0
  · exact of_okAlt _ _ ok1
  · exact of_okAlt _ _ ok2
  · exact of_okAlt _ _ ok3
  · exact of_okAlt _ _ ok4
  · exact of_okAlt _ _ ok5
  · exact of_okAlt _ _ ok6
  · exact of_okAlt _ _ ok7
  · exact of_okAlt _ _ ok8
  · exact of_okAlt _ _ ok9
  · exact of_okAlt _ _ ok10
  · exact of_okAlt _ _ ok11
  · exact of_okAlt _ _ ok12
  · exact of_okAlt _ _ ok13
  · exact of_okAlt _ _ ok14
  · exact of_okAlt _ _ ok15
  · exact of_okAlt _ _ ok16
  · exact of_okAlt _ _ ok17
  · exact of_okAlt _ _ ok18
  · exact of_okAlt _ _ ok19
  · exact of_okAlt _ _ ok20
  · exact of_okAlt _ _ ok21
  · exact of_okAlt _ _ ok22
  · exact of_okAlt _ _ ok23
  · exact of_okAlt _ _ ok24
  · exact of_okAlt _ _ ok25
  · exact of_okAlt _ _ ok26
  · exact of_okAlt _ _ ok27
  · exact of_okAlt _ _ ok28
  · exact of_okAlt _ _ ok29
  · exact of_okAlt _ _ ok30
  · exact of_okAlt _ _ ok31
  · exact of_okAlt _ _ ok32
  · exact of_okAlt _ _ ok33
  · exact of_okAlt _ _ ok34
  · exact of_okAlt _ _ ok35
  · exact of_okAlt _ _ ok36
  · exact of_okAlt _ _ ok37
  · exact of_okAlt _ _ ok38
  · exact of_okAlt _ _ ok39
