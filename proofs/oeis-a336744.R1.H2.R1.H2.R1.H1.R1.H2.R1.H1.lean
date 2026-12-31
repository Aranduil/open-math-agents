import OMAReductions.R_oeis_a336744_R1_H2_R1_H2_R1_H1_R1_H2_R1

/-!
The other hypotheses are unnecessary on this interval. Each base in [307,612]
has a nontrivial periodic point. For 279 bases the return takes one step:
writing m = bu+v, the identity v(v-1) = u(b-u) gives a fixed point.
For the other 27 bases we give a point on a longer cycle.
The return check adapts the finite orbit idea from
https://github.com/lefttosolve2/open-math-agents/pull/405807
-/

open OMA.S_oeis_a336744

-- Unroll three squares. The tail keeps this formula exact for arbitrary m.
private lemma splitSquare (b m : ℕ) (hb : 1 < b) :
    Ssq b m = (m % b)^2 + Ssq b (m / b) := by
  by_cases hm : m = 0
  · simp [hm, Ssq]
  unfold Ssq
  rw [Nat.digits_def' hb (Nat.pos_of_ne_zero hm)]
  rfl

private def advance (b m : ℕ) : ℕ :=
  let q := m / b
  let r := q / b
  let s := r / b
  (m % b)^2 + ((q % b)^2 + ((r % b)^2 + if s = 0 then 0 else Ssq b s))

private lemma advance_eq (b m : ℕ) (hb : 1 < b) : advance b m = Ssq b m := by
  rw [splitSquare b m hb, splitSquare b (m/b) hb, splitSquare b (m/b/b) hb]
  dsimp only [advance]
  split
  next h => simp [h, Ssq]
  next => rfl

private def run (b m p : ℕ) : ℕ :=
  Nat.rec m (fun _ x => advance b x) p

private lemma run_eq (b m p : ℕ) (hb : 1 < b) :
    run b m p = (Ssq b)^[p] m := by
  induction p with
  | zero => rfl
  | succ p ih =>
    change advance b (run b m p) = _
    rw [advance_eq _ _ hb, ih, Function.iterate_succ_apply']

-- Each row uses 18 bits for a point on the cycle and 8 for period minus one.
private def dataCycles : ℕ := 0x875000b3ca006458402d4610015840001cc9001b614000742003b3440036a10046c8400027200511b4000bea00097040004cd00038d002b3750019b0824152200025c400515900692140045880043fd00087fa0009400009c20000b5b8641031001375402934d0005bd0028ec5001b4000006ed00193388685c10013310008041003fe74027ccd001c1900678590002440003128000b284000fb20060174000488001618400213a00171d0026251003d400000d480016954a44188005c39000024100068c4002d9d0080194002085000e07400762a00135400244210011ef44417a2000cd00002cca0011000009c8800033540071e80005658662f090026c54006ef900374740040ca00011140222910004304006dba0040f1400296900073f400064900353840212290064cb4020e190034d000069a0001c604000a42000f2d40066cd00041000078690023090005a0a0032cd0000212000ef10008ac500403340062d50031384000bf50012af40007f900010100005fa0000b560409dd0045b04001388002f474001d1a00024905424aa002ee5000172000476940042cd001c840000b88002d604007ca8000d3c4002d51002d0000007a0000964000186d0013ce438219d000a3d001b14900707142047f5002b2500003c500040852068220011d641c01e50029b04019f150012ff4019b7d0029540001051004beb4003069000f310005029001b850018d4500055840189c10002ad0000562000b6d40182c50016d4c440fd20021d54017bd9006f9140411680005340000388001ba8c0d71950038fd400493d0005fb4000a4d009ab74042a4a00241d000483a00043940160c900360500005190022c840001ba00344a804085d000b8840044e800454340150610001a840012020009c04001a00001b6040146b90000d34000cf1005f04405405d0009900001329001f90400080200005846136f10002614003e800013ef42c17710001940000c800012804012a99002a110005295001db50001b88000b7100416da0000340e0394d00024900001910000c5001188d0006b9400048d0003bb40112a90010304003659001b074010cd50008090001475001abd000357a00159400047c800039d00033790019984001df2000aa500013e800195000009f5002667400044a00356900002dd001833400086800115a014ede50004240002fda0023f9000e8790006cc400016a0016d840022fd0031b6c180c22000df90000569000203400db310009e100006aa0015874003bed002105400d36900154500002a80003c7818ce4d002c7440028c1001440400c941001ec500005200003290000659002845000c1cd00021047003ca0013034002c20000585400ba7d0012c5000014500
private def row (i : ℕ) := (dataCycles >>> (26*i)) % 67108864
private def point (i : ℕ) := row i / 256
private def period (i : ℕ) := row i % 256 + 1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma checkAll : ∀ i : Fin 306,
    1 < point i.val ∧ run (307+i.val) (point i.val) (period i.val) = point i.val := by
  decide +kernel

private theorem whole_interval (b : ℕ) (lo : 306 < b) (hi : b ≤ 612) :
    ∃ m : ℕ, m ≠ 1 ∧ PerPt b m := by
  let i : Fin 306 := ⟨b-307, by omega⟩
  obtain ⟨h, e⟩ := checkAll i
  have hb : 307 + i.val = b := by dsimp [i]; omega
  rw [hb, run_eq b _ _ (by omega)] at e
  exact ⟨point i.val, ne_of_gt h, Nat.le_of_lt h, period i.val, Nat.succ_pos _, e⟩

theorem OMA.solution : OMA.R_oeis_a336744_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro b lo hi _ _ _ _ _ _ _
  exact whole_interval b lo hi
