import OMAReductions.R_oeis_a365474_R1

-- Credit: @PythonProgrammer77
-- https://oeis.org/A365474 and https://oeis.org/A365339
-- Builds on the even-index branch of @adavidzh. Earlier desk notes
-- identified the threshold 31951. The lower certificate below is independent.
namespace OMA.R_oeis_a365474_R1_H1_R1
open Finset OMA.S_oeis_a365474

/-- A bounded evaluation of Euler's totient. Strip one copy of the
smallest prime at a time, multiplying by p or p-1 as appropriate. -/
lemma strip (k n : ℕ) (h : 0 < n) (hb : n < 2 ^ k) :
    ((fun (f : ℕ → ℕ) (x : ℕ) => if x ≤ 1 then 1 else
      let p := x.minFac
      let m := x / p
      (if m % p = 0 then p else p - 1) * f m)^[k] (fun _ => 1)) n =
        n.totient := by
  induction k generalizing n with
  | zero => simp at hb; omega
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    by_cases hn : n ≤ 1
    · have : n = 1 := by omega
      subst n
      simp
    rw [if_neg hn]
    dsimp only
    have hp := Nat.minFac_prime (n := n) (by omega)
    have hm : 0 < n / n.minFac :=
      Nat.div_pos (Nat.le_of_dvd h (Nat.minFac_dvd n)) hp.pos
    have sm : n / n.minFac < 2 ^ k := by
      apply (Nat.div_lt_iff_lt_mul hp.pos).mpr
      rw [pow_succ] at hb
      exact hb.trans_le (Nat.mul_le_mul_left _ hp.two_le)
    rw [ih _ hm sm]
    have fac := Nat.mul_div_cancel' (Nat.minFac_dvd n)
    by_cases d : n.minFac ∣ n / n.minFac
    · rw [if_pos (Nat.dvd_iff_mod_eq_zero.mp d), ← Nat.totient_mul_of_prime_of_dvd hp d, fac]
    · rw [if_neg (mt Nat.dvd_iff_mod_eq_zero.mpr d),
          ← Nat.totient_mul_of_prime_of_not_dvd hp d, fac]

lemma chain_of_test (l : List ℕ)
    (h : l.length = 3491 ∧ (∀ i ∈ l, 0 < i ∧ i ≤ 31951) ∧
      let f := (fun (g : ℕ → ℕ) (x : ℕ) => if x ≤ 1 then 1 else
        let p := x.minFac
        let m := x / p
        (if m % p = 0 then p else p - 1) * g m)^[15] (fun _ => 1)
      l.IsChain (fun i j => i < j ∧ f i ≤ f j)) :
    ∃ S : Finset ℕ, S ⊆ Icc 1 31951 ∧ MonotoneOn Nat.totient (S : Set ℕ) ∧
      S.card = 3491 := by
  rcases h with ⟨len,bd,ch⟩
  let f := (fun (g : ℕ → ℕ) (x : ℕ) => if x ≤ 1 then 1 else
        let p := x.minFac
        let m := x / p
        (if m % p = 0 then p else p - 1) * g m)^[15] (fun _ => 1)
  let R := fun i j : ℕ => i < j ∧ f i ≤ f j
  have : Trans R R R := ⟨fun u v => ⟨u.1.trans v.1, u.2.trans v.2⟩⟩
  have pw : l.Pairwise R := (show l.IsChain R from ch).pairwise
  have ord : l.Pairwise (· < ·) := pw.imp (fun a => a.1)
  have eq (i : ℕ) (hi : i ∈ l) : f i = i.totient :=
    strip 15 i (bd i hi).1 (lt_of_le_of_lt (bd i hi).2 (by decide))
  refine ⟨l.toFinset, ?_, ?_, (List.toFinset_card_of_nodup ord.nodup).trans len⟩
  · intro x hx
    exact mem_Icc.mpr (bd x (List.mem_toFinset.mp hx))
  · intro x hx y hy hxy
    have mx := List.mem_toFinset.mp hx
    have my := List.mem_toFinset.mp hy
    rw [← eq x mx, ← eq y my]
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp mx
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp my
    rcases lt_trichotomy i j with a|a|a
    · exact (List.pairwise_iff_getElem.mp pw i j hi hj a).2
    · subst j
      exact le_rfl
    · exact (not_lt.mpr hxy (List.pairwise_iff_getElem.mp ord j i hj hi a)).elim

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 50000 in
lemma base_chain :
    ∃ S : Finset ℕ, S ⊆ Icc 1 31951 ∧ MonotoneOn Nat.totient (S : Set ℕ) ∧
      S.card = 3491 := by
  apply chain_of_test [
    1,2,3,4,6,8,10,12,14,15,16,20,24,26,28,32,34,
    40,48,50,52,56,58,62,64,68,74,76,82,88,92,94,104,105,
    112,116,118,122,124,128,136,142,146,148,152,158,164,165,166,172,178,
    184,188,194,195,202,206,212,214,218,226,232,236,244,248,254,255,256,
    262,268,274,278,284,285,292,296,298,302,314,316,328,332,334,344,346,
    356,358,362,376,382,386,388,394,398,404,412,424,428,436,446,452,454,
    458,466,472,478,482,488,495,496,502,508,512,514,524,526,536,538,542,
    548,554,556,562,568,584,585,592,596,604,614,622,626,628,632,634,656,
    664,668,674,688,692,694,698,706,712,716,718,724,734,752,758,764,766,
    772,776,778,788,794,796,802,808,818,824,838,842,844,856,862,866,872,
    878,886,892,898,904,908,914,916,922,926,932,944,956,958,964,975,976,
    992,998,1004,1006,1016,1018,1024,1028,1042,1048,1052,1072,1076,1082,1084,1096,1108,
    1112,1114,1124,1126,1132,1138,1142,1154,1168,1172,1174,1186,1192,1198,1202,1208,1214,
    1226,1228,1234,1238,1244,1252,1256,1264,1268,1275,1282,1286,1294,1304,1306,1318,1322,
    1324,1336,1346,1348,1354,1366,1384,1388,1396,1402,1412,1424,1432,1436,1438,1448,1454,
    1466,1468,1478,1486,1492,1502,1514,1516,1522,1528,1532,1538,1544,1552,1556,1576,1588,
    1592,1594,1604,1616,1618,1622,1636,1642,1646,1654,1658,1676,1678,1684,1688,1712,1714,
    1718,1724,1726,1732,1744,1755,1756,1762,1766,1772,1774,1784,1796,1808,1816,1822,1828,
    1832,1838,1844,1852,1858,1864,1868,1874,1882,1894,1906,1912,1916,1928,1934,1942,1948,
    1954,1964,1966,1982,1994,1996,2008,2012,2018,2032,2036,2038,2042,2048,2056,2062,2066,
    2078,2084,2096,2098,2104,2122,2126,2138,2152,2164,2168,2174,2182,2186,2188,2194,2206,
    2216,2224,2228,2234,2248,2252,2258,2264,2276,2284,2302,2306,2308,2336,2344,2348,2362,
    2372,2384,2386,2396,2402,2404,2416,2426,2428,2434,2446,2452,2456,2458,2462,2468,2474,
    2476,2488,2498,2504,2512,2528,2535,2536,2554,2558,2564,2566,2572,2578,2582,2588,2594,
    2602,2606,2612,2614,2636,2638,2642,2644,2648,2654,2672,2692,2696,2708,2722,2732,2734,
    2746,2762,2764,2776,2792,2798,2804,2818,2824,2836,2846,2854,2858,2866,2872,2876,2878,
    2896,2902,2906,2908,2918,2932,2936,2942,2956,2962,2966,2972,2974,2978,2984,2986,2998,
    3004,3022,3028,3032,3044,3056,3064,3076,3088,3092,3098,3106,3112,3118,3134,3142,3148,
    3158,3166,3176,3184,3188,3194,3202,3208,3214,3218,3226,3236,3238,3242,3244,3254,3272,
    3274,3284,3292,3308,3314,3316,3326,3334,3338,3352,3356,3368,3376,3386,3394,3398,3412,
    3418,3428,3436,3442,3448,3452,3464,3466,3482,3494,3506,3508,3512,3518,3524,3532,3544,
    3548,3554,3568,3574,3578,3592,3616,3622,3628,3644,3646,3656,3664,3676,3688,3694,3704,
    3716,3728,3736,3742,3746,3748,3754,3758,3764,3778,3788,3802,3812,3824,3826,3832,3856,
    3862,3866,3868,3884,3896,3898,3902,3908,3928,3932,3946,3958,3964,3974,3986,3988,3992,
    3994,3998,4016,4024,4034,4036,4052,4054,4058,4072,4076,4078,4084,4096,4112,4124,4126,
    4132,4138,4156,4162,4168,4174,4178,4184,4196,4198,4204,4222,4226,4244,4252,4258,4262,
    4274,4276,4282,4286,4304,4306,4322,4328,4336,4348,4358,4364,4372,4376,4388,4406,4412,
    4414,4432,4436,4442,4456,4468,4474,4478,4486,4492,4504,4516,4528,4534,4538,4546,4552,
    4562,4568,4574,4586,4594,4604,4612,4616,4618,4622,4652,4666,4678,4682,4684,4696,4702,
    4714,4724,4744,4748,4754,4762,4766,4772,4778,4786,4792,4798,4804,4808,4832,4834,4846,
    4852,4856,4868,4874,4882,4892,4894,4904,4912,4916,4918,4924,4936,4946,4948,4952,4954,
    4976,4996,5008,5024,5036,5042,5048,5072,5078,5086,5098,5102,5108,5114,5116,5128,5132,
    5144,5156,5158,5164,5176,5182,5186,5187,5188,5204,5212,5218,5224,5228,5234,5242,5266,
    5272,5276,5284,5288,5296,5313,5314,5318,5326,5342,5354,5366,5374,5378,5384,5392,5398,
    5416,5422,5426,5438,5444,5458,5464,5468,5482,5492,5498,5506,5524,5528,5534,5552,5554,
    5578,5582,5594,5596,5602,5608,5636,5648,5666,5672,5674,5686,5692,5702,5708,5714,5716,
    5722,5732,5744,5752,5756,5758,5774,5788,5794,5804,5806,5812,5816,5818,5834,5836,5854,
    5864,5872,5878,5884,5906,5912,5914,5924,5926,5932,5938,5944,5948,5956,5968,5972,5996,
    5998,6002,6008,6022,6038,6044,6046,6056,6064,6074,6082,6088,6092,6098,6122,6124,6134,
    6152,6158,6166,6172,6178,6184,6196,6212,6224,6236,6238,6242,6268,6274,6284,6296,6316,
    6326,6332,6334,6338,6352,6368,6376,6382,6388,6404,6416,6418,6428,6434,6436,6442,6452,
    6458,6472,6476,6484,6488,6502,6506,6508,6514,6518,6544,6548,6568,6584,6598,6602,6616,
    6626,6628,6632,6638,6646,6652,6658,6662,6668,6676,6686,6704,6712,6718,6722,6736,6742,
    6746,6772,6778,6782,6788,6796,6814,6824,6826,6836,6856,6866,6872,6884,6896,6898,6904,
    6914,6922,6926,6932,6934,6938,6964,6982,6988,6998,7012,7016,7024,7034,7036,7048,7054,
    7058,7064,7066,7078,7082,7096,7108,7114,7118,7132,7142,7148,7156,7162,7166,7184,7186,
    7204,7214,7226,7234,7244,7246,7256,7262,7274,7288,7292,7312,7318,7324,7342,7346,7352,
    7354,7376,7382,7388,7394,7408,7418,7432,7438,7444,7454,7466,7468,7478,7484,7492,7496,
    7508,7516,7522,7528,7534,7538,7556,7558,7576,7586,7594,7604,7606,7624,7628,7642,7646,
    7652,7664,7666,7694,7702,7706,7724,7726,7732,7736,7754,7762,7768,7778,7792,7796,7804,
    7816,7822,7834,7838,7856,7858,7864,7886,7892,7894,7916,7928,7934,7948,7972,7976,7984,
    7988,7996,8002,8006,8012,8014,8026,8038,8042,8044,8054,8068,8072,8098,8104,8108,8114,
    8116,8144,8146,8152,8156,8158,8168,8182,8186,8192,8198,8212,8222,8248,8252,8254,8258,
    8264,8266,8276,8278,8306,8312,8314,8318,8324,8336,8348,8354,8356,8368,8392,8396,8402,
    8408,8422,8434,8438,8444,8452,8458,8462,8482,8488,8504,8506,8516,8518,8522,8524,8542,
    8546,8548,8552,8564,8566,8572,8578,8608,8612,8644,8656,8672,8674,8678,8696,8698,8714,
    8716,8728,8744,8752,8776,8782,8794,8812,8818,8824,8828,8842,8846,8852,8872,8882,8884,
    8894,8912,8914,8926,8936,8948,8956,8962,8966,8972,8984,8986,9008,9014,9026,9032,9034,
    9038,9046,9068,9076,9092,9094,9098,9122,9124,9136,9148,9166,9172,9182,9188,9194,9208,
    9224,9232,9236,9242,9244,9274,9278,9286,9298,9304,9314,9326,9332,9346,9356,9358,9364,
    9368,9382,9388,9404,9406,9428,9442,9448,9458,9466,9488,9496,9502,9508,9518,9524,9532,
    9544,9556,9566,9572,9574,9578,9586,9596,9598,9602,9608,9616,9626,9634,9644,9662,9668,
    9692,9704,9712,9722,9736,9742,9748,9754,9764,9778,9784,9788,9808,9824,9832,9836,9838,
    9848,9862,9866,9868,9874,9886,9892,9896,9904,9908,9914,9934,9938,9946,9974,9986,9992,
    9998,10006,10012,10018,10022,10042,10046,10072,10078,10084,10096,10102,10118,10124,10154,10156,10162,
    10172,10174,10196,10198,10202,10204,10216,10226,10228,10232,10238,10256,10264,10288,10294,10306,10312,
    10316,10328,10334,10352,10358,10364,10372,10376,10378,10394,10408,10418,10424,10436,10448,10456,10462,
    10466,10468,10474,10484,10522,10532,10544,10546,10552,10558,10562,10568,10576,10592,10594,10606,10616,
    10618,10628,10636,10646,10652,10666,10684,10694,10702,10708,10732,10748,10756,10768,10772,10774,10786,
    10796,10798,10814,10826,10828,10834,10838,10844,10852,10862,10874,10876,10882,10888,10898,10916,10928,
    10936,10942,10954,10958,10964,10966,10984,10996,11002,11006,11012,11014,11038,11042,11048,11056,11062,
    11068,11104,11108,11114,11126,11138,11146,11156,11162,11164,11182,11188,11192,11204,11216,11246,11272,
    11276,11278,11282,11294,11302,11306,11314,11318,11332,11344,11348,11366,11372,11378,11384,11386,11402,
    11404,11416,11422,11428,11432,11434,11444,11464,11474,11482,11486,11504,11512,11516,11548,11558,11566,
    11576,11582,11588,11602,11608,11612,11614,11624,11632,11636,11642,11654,11668,11672,11678,11686,11698,
    11702,11708,11714,11728,11734,11738,11756,11758,11762,11768,11794,11806,11812,11824,11828,11848,11852,
    11854,11864,11876,11878,11884,11896,11906,11912,11936,11944,11962,11974,11992,11996,12004,12016,12022,
    12044,12058,12074,12076,12088,12092,12094,12112,12128,12134,12146,12148,12158,12164,12176,12178,12184,
    12196,12202,12226,12242,12244,12248,12262,12266,12268,12286,12304,12316,12326,12332,12344,12346,12356,
    12368,12392,12394,12398,12406,12424,12434,12436,12442,12458,12472,12476,12484,12494,12514,12526,12536,
    12538,12542,12548,12554,12568,12574,12592,12598,12602,12622,12632,12634,12646,12652,12658,12664,12668,
    12674,12676,12704,12706,12718,12722,12724,12734,12746,12748,12758,12764,12776,12778,12794,12808,12832,
    12836,12842,12856,12868,12872,12884,12898,12904,12916,12944,12946,12952,12962,12968,12976,12982,13004,
    13012,13016,13028,13036,13042,13058,13088,13096,13102,13106,13136,13138,13142,13154,13168,13196,13198,
    13204,13214,13232,13238,13252,13256,13264,13274,13276,13292,13304,13306,13316,13318,13322,13324,13336,
    13346,13352,13358,13372,13378,13382,13388,13402,13406,13424,13436,13438,13444,13472,13474,13484,13492,
    13522,13526,13544,13556,13558,13562,13564,13576,13582,13586,13592,13606,13628,13648,13652,13654,13658,
    13666,13672,13682,13712,13714,13726,13732,13738,13742,13768,13792,13796,13808,13814,13822,13828,13834,
    13844,13852,13864,13868,13876,13894,13898,13918,13922,13928,13934,13942,13954,13964,13966,13976,13982,
    13994,13996,14002,14024,14032,14038,14044,14054,14068,14072,14078,14096,14108,14114,14116,14128,14132,
    14138,14156,14158,14164,14192,14206,14216,14218,14228,14236,14242,14254,14258,14264,14284,14296,14302,
    14312,14318,14324,14332,14368,14372,14374,14386,14408,14414,14422,14426,14428,14438,14452,14458,14468,
    14474,14488,14492,14494,14512,14524,14548,14566,14572,14584,14594,14614,14618,14636,14642,14648,14662,
    14666,14684,14692,14698,14702,14708,14752,14764,14776,14786,14788,14816,14822,14834,14836,14864,14866,
    14876,14888,14902,14908,14914,14918,14932,14936,14954,14956,14962,14968,14974,14978,14984,14992,14998,
    15016,15032,15034,15044,15056,15058,15068,15074,15076,15082,15094,15098,15112,15116,15118,15122,15152,
    15154,15166,15172,15178,15182,15188,15208,15212,15214,15248,15256,15278,15284,15286,15292,15298,15304,
    15328,15332,15338,15346,15362,15374,15382,15388,15398,15404,15406,15412,15434,15448,15452,15454,15464,
    15472,15482,15506,15508,15514,15518,15524,15536,15556,15561,15584,15586,15592,15608,15632,15634,15644,
    15646,15658,15668,15676,15682,15692,15706,15716,15728,15734,15746,15754,15758,15766,15772,15784,15788,
    15802,15814,15832,15838,15856,15866,15868,15874,15896,15898,15902,15926,15944,15952,15968,15976,15986,
    15992,16004,16012,16018,16024,16028,16034,16052,16076,16078,16084,16088,16106,16108,16118,16136,16144,
    16162,16174,16178,16186,16196,16208,16215,16216,16222,16228,16232,16234,16246,16288,16292,16304,16312,
    16316,16322,16336,16342,16358,16364,16372,16382,16384,16396,16418,16424,16438,16442,16444,16462,16466,
    16474,16496,16504,16508,16516,16528,16532,16538,16546,16552,16556,16574,16582,16586,16594,16612,16624,
    16628,16634,16636,16648,16658,16664,16696,16706,16708,16712,16736,16738,16754,16774,16778,16792,16804,
    16816,16838,16844,16846,16858,16862,16868,16876,16888,16894,16904,16916,16922,16924,16934,16964,16976,
    17008,17012,17026,17032,17036,17042,17044,17048,17054,17074,17078,17084,17086,17092,17096,17104,17128,
    17132,17144,17146,17156,17162,17188,17194,17198,17218,17224,17246,17254,17258,17282,17288,17294,17308,
    17326,17338,17348,17354,17356,17362,17378,17392,17396,17398,17414,17426,17428,17432,17438,17456,17462,
    17474,17488,17492,17494,17506,17522,17552,17558,17564,17566,17588,17606,17614,17624,17636,17638,17642,
    17656,17662,17674,17678,17684,17692,17698,17704,17722,17726,17744,17764,17768,17774,17786,17788,17824,
    17828,17846,17852,17858,17872,17882,17896,17902,17912,17924,17926,17932,17938,17944,17968,17972,17998,
    18002,18008,18014,18022,18026,18028,18052,18064,18068,18076,18082,18086,18092,18098,18118,18136,18152,
    18184,18188,18196,18206,18218,18244,18248,18254,18266,18268,18274,18296,18302,18314,18322,18332,18344,
    18346,18362,18364,18376,18388,18398,18406,18412,18418,18448,18464,18472,18478,18482,18484,18488,18514,
    18548,18554,18556,18562,18566,18572,18586,18596,18608,18622,18628,18638,18646,18652,18664,18674,18682,
    18686,18692,18698,18712,18716,18728,18736,18742,18754,18764,18776,18782,18794,18808,18812,18826,18838,
    18842,18856,18862,18866,18874,18878,18884,18896,18916,18922,18926,18932,18934,18946,18958,18968,18992,
    18994,19004,19016,19022,19036,19042,19048,19064,19066,19088,19094,19102,19112,19132,19144,19148,19156,
    19172,19174,19192,19196,19202,19204,19216,19232,19238,19246,19252,19258,19262,19268,19288,19298,19322,
    19324,19336,19354,19358,19378,19384,19394,19408,19424,19438,19442,19444,19472,19478,19484,19486,19496,
    19498,19508,19528,19534,19538,19556,19568,19576,19582,19606,19612,19622,19634,19636,19664,19666,19672,
    19676,19678,19696,19702,19714,19718,19724,19732,19736,19742,19748,19766,19772,19774,19784,19792,19802,
    19804,19816,19828,19846,19858,19862,19868,19876,19882,19892,19898,19934,19946,19948,19972,19984,19996,
    20012,20014,20018,20024,20036,20044,20074,20078,20084,20092,20122,20134,20138,20156,20158,20168,20182,
    20186,20198,20204,20206,20222,20236,20248,20266,20278,20282,20302,20308,20312,20318,20324,20326,20338,
    20344,20348,20354,20362,20386,20392,20396,20404,20408,20422,20428,20446,20452,20456,20464,20476,20486,
    20494,20506,20528,20534,20542,20546,20576,20578,20588,20602,20606,20612,20624,20626,20632,20642,20656,
    20662,20666,20668,20674,20684,20686,20714,20716,20728,20738,20744,20752,20756,20782,20788,20798,20816,
    20836,20848,20854,20858,20866,20872,20896,20906,20908,20914,20918,20924,20926,20932,20936,20948,20954,
    20968,20974,20998,21002,21026,21044,21058,21064,21088,21092,21104,21116,21118,21124,21136,21152,21176,
    21178,21188,21194,21202,21212,21214,21232,21236,21256,21262,21272,21278,21292,21304,21314,21326,21332,
    21334,21368,21374,21382,21388,21404,21416,21418,21422,21446,21458,21464,21466,21478,21496,21506,21512,
    21536,21544,21548,21562,21572,21578,21592,21596,21598,21628,21652,21656,21662,21668,21674,21676,21688,
    21694,21704,21706,21718,21722,21724,21734,21748,21752,21764,21766,21772,21778,21782,21796,21806,21818,
    21832,21856,21872,21874,21878,21884,21898,21908,21914,21916,21928,21932,21946,21968,21974,21986,21992,
    22004,22006,22012,22024,22028,22054,22076,22084,22096,22112,22114,22118,22124,22136,22138,22142,22166,
    22174,22186,22216,22226,22228,22234,22238,22252,22262,22276,22292,22298,22312,22318,22322,22324,22328,
    22342,22346,22354,22364,22376,22384,22394,22408,22424,22426,22478,22486,22492,22502,22514,22522,22544,
    22546,22552,22556,22558,22564,22574,22588,22598,22604,22612,22622,22628,22634,22636,22642,22658,22664,
    22688,22696,22702,22706,22732,22738,22744,22756,22768,22772,22786,22798,22804,22808,22832,22844,22846,
    22856,22864,22868,22874,22888,22894,22928,22934,22942,22948,22964,22966,22972,22978,22982,22994,22996,
    23006,23024,23032,23038,23054,23096,23098,23102,23116,23132,23152,23158,23164,23176,23186,23194,23204,
    23216,23224,23228,23234,23248,23264,23266,23272,23284,23308,23314,23336,23344,23354,23356,23362,23372,
    23378,23396,23398,23402,23404,23416,23428,23434,23438,23444,23462,23468,23476,23486,23512,23516,23524,
    23536,23554,23558,23566,23578,23588,23602,23612,23614,23624,23648,23655,23656,23662,23666,23678,23696,
    23704,23708,23728,23734,23752,23756,23768,23774,23792,23794,23806,23812,23824,23846,23854,23866,23878,
    23882,23906,23918,23924,23938,23942,23948,23962,23984,23992,24008,24014,24022,24028,24044,24074,24082,
    24088,24098,24116,24142,24146,24148,24152,24176,24184,24188,24194,24202,24212,24214,24218,24226,24238,
    24268,24286,24292,24296,24298,24314,24316,24322,24328,24352,24356,24368,24392,24394,24404,24406,24422,
    24452,24454,24478,24482,24484,24488,24496,24502,24506,24524,24526,24532,24536,24538,24554,24562,24572,
    24578,24602,24604,24632,24646,24652,24658,24664,24688,24692,24694,24712,24736,24746,24754,24758,24784,
    24788,24796,24802,24812,24818,24826,24842,24844,24866,24868,24872,24874,24884,24902,24914,24916,24944,
    24946,24952,24958,24968,24974,24982,24988,24994,25006,25022,25028,25034,25052,25054,25072,25076,25078,
    25082,25084,25096,25106,25108,25136,25138,25148,25154,25166,25178,25196,25202,25204,25222,25226,25238,
    25244,25264,25268,25274,25282,25292,25294,25304,25306,25316,25328,25336,25342,25348,25352,25365,25372,
    25378,25394,25406,25412,25426,25436,25442,25444,25448,25468,25478,25486,25492,25496,25514,25516,25528,
    25552,25556,25562,25582,25588,25598,25616,25618,25624,25642,25646,25658,25672,25682,25684,25706,25708,
    25736,25744,25768,25778,25786,25796,25798,25804,25814,25822,25832,25834,25838,25846,25876,25882,25892,
    25904,25906,25918,25924,25936,25952,25958,25964,25966,26002,26008,26014,26018,26024,26032,26056,26066,
    26072,26074,26084,26086,26098,26116,26126,26168,26186,26188,26198,26204,26206,26212,26218,26242,26252,
    26254,26276,26284,26294,26302,26308,26318,26324,26326,26342,26354,26366,26374,26392,26396,26408,26428,
    26434,26438,26456,26458,26476,26482,26498,26504,26512,26528,26534,26548,26552,26584,26594,26608,26612,
    26618,26626,26632,26636,26644,26648,26654,26672,26674,26678,26692,26704,26716,26734,26744,26756,26762,
    26764,26776,26794,26798,26804,26812,26822,26834,26836,26842,26872,26876,26882,26888,26902,26914,26926,
    26932,26938,26948,26954,26968,26974,26984,26998,27026,27044,27046,27052,27074,27088,27106,27112,27116,
    27124,27128,27134,27152,27154,27164,27172,27184,27194,27212,27226,27238,27256,27266,27296,27298,27304,
    27308,27316,27332,27344,27358,27362,27364,27374,27382,27386,27394,27418,27422,27428,27442,27446,27452,
    27458,27464,27476,27484,27502,27514,27518,27526,27532,27568,27578,27592,27596,27598,27614,27628,27644,
    27645,27656,27658,27662,27668,27682,27688,27704,27728,27736,27746,27752,27754,27758,27766,27788,27796,
    27802,27806,27814,27826,27836,27842,27844,27856,27862,27866,27868,27884,27908,27928,27932,27934,27952,
    27964,27988,27992,27994,27998,28004,28018,28022,28048,28052,28058,28066,28076,28088,28102,28108,28114,
    28136,28144,28156,28162,28166,28172,28174,28216,28228,28232,28256,28264,28276,28286,28298,28306,28312,
    28316,28318,28328,28346,28354,28384,28394,28412,28414,28432,28436,28442,28456,28472,28484,28486,28498,
    28502,28508,28516,28528,28562,28568,28592,28604,28606,28624,28636,28642,28648,28654,28664,28682,28694,
    28708,28738,28744,28748,28772,28774,28778,28785,28802,28816,28822,28828,28838,28844,28846,28852,28856,
    28862,28874,28876,28894,28898,28904,28916,28922,28936,28948,28958,28976,28978,28984,28988,29006,29012,
    29038,29048,29066,29074,29086,29096,29098,29102,29114,29122,29126,29132,29144,29168,29182,29186,29188,
    29228,29236,29242,29254,29258,29266,29272,29278,29284,29296,29306,29314,29324,29332,29338,29368,29384,
    29396,29398,29404,29416,29426,29434,29446,29462,29474,29476,29482,29494,29506,29518,29528,29534,29552,
    29558,29566,29572,29576,29594,29608,29626,29642,29644,29654,29662,29668,29672,29686,29728,29732,29734,
    29738,29752,29758,29776,29782,29794,29804,29816,29828,29836,29846,29858,29864,29872,29878,29894,29902,
    29908,29912,29914,29924,29936,29938,29948,29956,29968,29984,29996,30026,30028,30034,30064,30068,30088,
    30092,30106,30116,30122,30136,30146,30148,30152,30154,30164,30166,30182,30188,30196,30202,30224,30232,
    30236,30242,30244,30262,30274,30278,30292,30298,30308,30322,30332,30344,30346,30356,30364,30376,30386,
    30398,30416,30424,30428,30434,30454,30466,30482,30484,30512,30518,30526,30538,30542,30554,30556,30568,
    30572,30574,30578,30584,30596,30608,30614,30626,30638,30658,30664,30676,30692,30698,30718,30722,30724,
    30746,30748,30754,30764,30766,30776,30782,30796,30802,30808,30812,30824,30826,30854,30868,30878,30886,
    30892,30904,30908,30928,30944,30946,30964,30986,30994,31012,31016,31022,31028,31036,31048,31072,31082,
    31102,31112,31118,31138,31156,31162,31166,31172,31184,31202,31216,31238,31256,31258,31268,31282,31288,
    31292,31294,31298,31316,31322,31336,31342,31352,31358,31364,31366,31384,31412,31432,31448,31454,31462,
    31466,31468,31474,31478,31492,31498,31508,31516,31522,31532,31534,31544,31546,31568,31576,31582,31594,
    31604,31606,31618,31628,31634,31646,31664,31676,31712,31718,31732,31736,31748,31754,31762,31774,31778,
    31792,31796,31802,31804,31814,31826,31838,31846,31852,31874,31888,31904,31905,31911,31917,31923,31925,
    31927,31933,31939,31943,31949,31951]
  decide +kernel

/-- Count an interval by the small-factor test. -/
lemma block (s n : ℕ) (hs : 1 ≤ s) :
    (s+n).primeCounting = s.primeCounting +
      ((List.range' (s+1) n).filter (fun p => decide (p.minFac = p))).length := by
  induction n with
  | zero => simp
  | succ n ih =>
    have step (a : ℕ) : (a+1).primeCounting = a.primeCounting +
        if (a+1).Prime then 1 else 0 := Nat.count_succ _ _
    have iff : (s+n+1).Prime ↔ (s+1+n).minFac = s+1+n := by
      rw [show s+1+n = s+n+1 by omega]
      exact ⟨fun hp => hp.minFac_eq, fun h =>
        h ▸ Nat.minFac_prime (n := s+n+1) (by omega)⟩
    rw [← Nat.add_assoc, step, ih, List.range'_1_concat, List.filter_append,
        List.length_append, Nat.add_assoc]
    by_cases hp : (s+n+1).Prime
    · simp [hp, iff.mp hp]
    · simp [hp, mt iff.mpr hp]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 15000 in
lemma count1001 : Nat.primeCounting 1001 = 168 := by
  rw [show 1001 = 1 + 1000 by decide, block _ _ (by decide), Nat.primeCounting_one]
  decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 15000 in
lemma count2001 : Nat.primeCounting 2001 = 303 := by
  rw [show 2001 = 1001 + 1000 by decide, block _ _ (by decide), count1001]
  decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 15000 in
lemma count3001 : Nat.primeCounting 3001 = 431 := by
  rw [show 3001 = 2001 + 1000 by decide, block _ _ (by decide), count2001]
  decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 15000 in
lemma count4001 : Nat.primeCounting 4001 = 551 := by
  rw [show 4001 = 3001 + 1000 by decide, block _ _ (by decide), count3001]
  decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 15000 in
lemma count5001 : Nat.primeCounting 5001 = 669 := by
  rw [show 5001 = 4001 + 1000 by decide, block _ _ (by decide), count4001]
  decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 15000 in
lemma count6001 : Nat.primeCounting 6001 = 783 := by
  rw [show 6001 = 5001 + 1000 by decide, block _ _ (by decide), count5001]
  decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 15000 in
lemma count7001 : Nat.primeCounting 7001 = 901 := by
  rw [show 7001 = 6001 + 1000 by decide, block _ _ (by decide), count6001]
  decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 15000 in
lemma count8001 : Nat.primeCounting 8001 = 1007 := by
  rw [show 8001 = 7001 + 1000 by decide, block _ _ (by decide), count7001]
  decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 15000 in
lemma count9001 : Nat.primeCounting 9001 = 1118 := by
  rw [show 9001 = 8001 + 1000 by decide, block _ _ (by decide), count8001]
  decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 15000 in
lemma count10001 : Nat.primeCounting 10001 = 1229 := by
  rw [show 10001 = 9001 + 1000 by decide, block _ _ (by decide), count9001]
  decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 15000 in
lemma count11001 : Nat.primeCounting 11001 = 1335 := by
  rw [show 11001 = 10001 + 1000 by decide, block _ _ (by decide), count10001]
  decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 15000 in
lemma count12001 : Nat.primeCounting 12001 = 1438 := by
  rw [show 12001 = 11001 + 1000 by decide, block _ _ (by decide), count11001]
  decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 15000 in
lemma count13001 : Nat.primeCounting 13001 = 1548 := by
  rw [show 13001 = 12001 + 1000 by decide, block _ _ (by decide), count12001]
  decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 15000 in
lemma count14001 : Nat.primeCounting 14001 = 1652 := by
  rw [show 14001 = 13001 + 1000 by decide, block _ _ (by decide), count13001]
  decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 15000 in
lemma count15001 : Nat.primeCounting 15001 = 1754 := by
  rw [show 15001 = 14001 + 1000 by decide, block _ _ (by decide), count14001]
  decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 15000 in
lemma count16001 : Nat.primeCounting 16001 = 1863 := by
  rw [show 16001 = 15001 + 1000 by decide, block _ _ (by decide), count15001]
  decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 15000 in
lemma count17001 : Nat.primeCounting 17001 = 1960 := by
  rw [show 17001 = 16001 + 1000 by decide, block _ _ (by decide), count16001]
  decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 15000 in
lemma count18001 : Nat.primeCounting 18001 = 2064 := by
  rw [show 18001 = 17001 + 1000 by decide, block _ _ (by decide), count17001]
  decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 15000 in
lemma count19001 : Nat.primeCounting 19001 = 2159 := by
  rw [show 19001 = 18001 + 1000 by decide, block _ _ (by decide), count18001]
  decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 15000 in
lemma count20001 : Nat.primeCounting 20001 = 2262 := by
  rw [show 20001 = 19001 + 1000 by decide, block _ _ (by decide), count19001]
  decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 15000 in
lemma count21001 : Nat.primeCounting 21001 = 2361 := by
  rw [show 21001 = 20001 + 1000 by decide, block _ _ (by decide), count20001]
  decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 15000 in
lemma count22001 : Nat.primeCounting 22001 = 2464 := by
  rw [show 22001 = 21001 + 1000 by decide, block _ _ (by decide), count21001]
  decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 15000 in
lemma count23001 : Nat.primeCounting 23001 = 2564 := by
  rw [show 23001 = 22001 + 1000 by decide, block _ _ (by decide), count22001]
  decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 15000 in
lemma count24001 : Nat.primeCounting 24001 = 2669 := by
  rw [show 24001 = 23001 + 1000 by decide, block _ _ (by decide), count23001]
  decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 15000 in
lemma count25001 : Nat.primeCounting 25001 = 2762 := by
  rw [show 25001 = 24001 + 1000 by decide, block _ _ (by decide), count24001]
  decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 15000 in
lemma count26001 : Nat.primeCounting 26001 = 2860 := by
  rw [show 26001 = 25001 + 1000 by decide, block _ _ (by decide), count25001]
  decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 15000 in
lemma count27001 : Nat.primeCounting 27001 = 2961 := by
  rw [show 27001 = 26001 + 1000 by decide, block _ _ (by decide), count26001]
  decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 15000 in
lemma count28001 : Nat.primeCounting 28001 = 3056 := by
  rw [show 28001 = 27001 + 1000 by decide, block _ _ (by decide), count27001]
  decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 15000 in
lemma count29001 : Nat.primeCounting 29001 = 3153 := by
  rw [show 29001 = 28001 + 1000 by decide, block _ _ (by decide), count28001]
  decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 15000 in
lemma count30001 : Nat.primeCounting 30001 = 3245 := by
  rw [show 30001 = 29001 + 1000 by decide, block _ _ (by decide), count29001]
  decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 15000 in
lemma count31001 : Nat.primeCounting 31001 = 3340 := by
  rw [show 31001 = 30001 + 1000 by decide, block _ _ (by decide), count30001]
  decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 15000 in
lemma count31951 : Nat.primeCounting 31951 = 3427 := by
  rw [show 31951 = 31001 + 950 by decide, block _ _ (by decide), count31001]
  decide +kernel

/-!
A prime q can be inserted into a chain if every later totient is at least
q-1. All earlier totients are automatically at most q-1. Choose the largest
such prime in [2,m], using 1 as a sentinel. In the suffix every remaining
prime is blocked by a later point, and all suffix points are composite.

The first test uses the exact prefix maximum at one of finitely many
possible starts. The second is a local comparison on the interval alone.
The lower certificate and prime extension make both tests necessary too.
-/

/-- A block starting at 1 or at a prime below the threshold. -/
def H1 : Prop :=
  ∀ x y : ℕ, (x = 1 ∨ x.Prime) → x < 31951 → x ≤ y →
    ∀ T : Finset ℕ, T ⊆ Ioc x y → MonotoneOn Nat.totient (T : Set ℕ) →
    (∀ n ∈ T, ¬n.Prime ∧ x - 1 ≤ n.totient) →
    (∀ q ∈ Ioc x y, q.Prime → ∃ n ∈ T, q < n ∧ n.totient < q - 1) →
    L x + T.card ≤ y.primeCounting + 64

/-- A block starting at a prime at or above the threshold. -/
def H2 : Prop :=
  ∀ x y : ℕ, x.Prime → 31951 ≤ x → x ≤ y →
    ∀ T : Finset ℕ, T ⊆ Ioc x y → MonotoneOn Nat.totient (T : Set ℕ) →
    (∀ n ∈ T, ¬n.Prime ∧ x - 1 ≤ n.totient) →
    (∀ q ∈ Ioc x y, q.Prime → ∃ n ∈ T, q < n ∧ n.totient < q - 1) →
    T.card ≤ y.primeCounting - x.primeCounting

lemma realized (m : ℕ) : ∃ S : Finset ℕ, S ⊆ Icc 1 m ∧
    MonotoneOn Nat.totient (S : Set ℕ) ∧ S.card = L m := by
  refine Nat.sSup_mem (s := {c : ℕ | ∃ S : Finset ℕ, S ⊆ Icc 1 m ∧
    MonotoneOn Nat.totient (S : Set ℕ) ∧ S.card = c}) ?_ ?_
  · exact ⟨0, ∅, empty_subset _, by simp [MonotoneOn], rfl⟩
  · use (Icc 1 m).card
    rintro _ ⟨S, sub, _, rfl⟩
    exact card_le_card sub

lemma lower_from {m : ℕ} (S : Finset ℕ) (sub : S ⊆ Icc 1 m)
    (mono : MonotoneOn Nat.totient (S : Set ℕ)) : S.card ≤ L m := by
  unfold L
  refine le_csSup (s := {c : ℕ | ∃ T : Finset ℕ, T ⊆ Icc 1 m ∧
    MonotoneOn Nat.totient (T : Set ℕ) ∧ T.card = c}) ?_ ⟨S, sub, mono, rfl⟩
  use (Icc 1 m).card
  rintro _ ⟨T, su, _, rfl⟩
  exact card_le_card su

/-- Split any chain at an index and bound its prefix. -/
lemma split_le {m : ℕ} {S : Finset ℕ} (sub : S ⊆ Icc 1 m)
    (mono : MonotoneOn Nat.totient (S : Set ℕ)) (x : ℕ) :
    S.card ≤ L x + (S.filter fun n => x < n).card := by
  have h : (S.filter fun n => n ≤ x).card ≤ L x := by
    apply lower_from
    · intro n hn
      obtain ⟨hs,hl⟩ := mem_filter.mp hn
      exact mem_Icc.mpr ⟨(mem_Icc.mp (sub hs)).1, hl⟩
    · exact mono.mono (fun _ hn => (mem_filter.mp hn).1)
  have e := card_filter_add_card_filter_not (s := S) (fun n => n ≤ x)
  simp only [not_le] at e
  omega

lemma upper (h₁ : H1) (h₂ : H2) (m : ℕ) : L m ≤ m.primeCounting + 64 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    obtain ⟨S,sub,mono,sz⟩ := realized m
    by_cases zm : m = 0
    · have h := card_le_card sub
      rw [Nat.card_Icc] at h
      omega
    by_cases pm : m.Prime
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero zm
      have step : j.succ.primeCounting = j.primeCounting + 1 := by
        have t : (j+1).primeCounting = j.primeCounting +
            if (j+1).Prime then 1 else 0 := Nat.count_succ _ _
        rw [t, if_pos pm]
      have h : (S.filter fun n => j < n).card ≤ 1 := by
        apply card_le_one.mpr
        intro a ha b hb
        obtain ⟨ha,la⟩ := mem_filter.mp ha
        obtain ⟨hb,lb⟩ := mem_filter.mp hb
        have := (mem_Icc.mp (sub ha)).2
        have := (mem_Icc.mp (sub hb)).2
        omega
      have t := split_le sub mono j
      have u := ih j j.lt_succ_self
      omega
    let F := (Icc 1 m).filter fun q =>
      (q = 1 ∨ q.Prime) ∧ ∀ n ∈ S, q < n → q - 1 ≤ n.totient
    have ne : F.Nonempty := by
      refine ⟨1, mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, by omega⟩, Or.inl rfl, ?_⟩⟩
      intro n _ _
      exact Nat.zero_le _
    let x := F.max' ne
    obtain ⟨hi,px,compat⟩ := mem_filter.mp (F.max'_mem ne)
    have hx : x ≤ m := (mem_Icc.mp hi).2
    let T := S.filter fun n => x < n
    have st : T ⊆ Ioc x m := by
      intro n hn
      obtain ⟨hs,hl⟩ := mem_filter.mp hn
      exact mem_Ioc.mpr ⟨hl, (mem_Icc.mp (sub hs)).2⟩
    have mt : MonotoneOn Nat.totient (T : Set ℕ) :=
      mono.mono (fun _ h => (mem_filter.mp h).1)
    have cover : ∀ q ∈ Ioc x m, q.Prime → ∃ n ∈ T, q < n ∧ n.totient < q - 1 := by
      intro q hq pq
      obtain ⟨lo,up⟩ := mem_Ioc.mp hq
      by_contra! no
      apply (not_le.mpr lo)
      refine le_max' F q (mem_filter.mpr ⟨mem_Icc.mpr ⟨pq.pos,up⟩, Or.inr pq, ?_⟩)
      intro n hn lt
      exact no n (mem_filter.mpr ⟨hn,lo.trans lt⟩) lt
    have good : ∀ n ∈ T, ¬n.Prime ∧ x - 1 ≤ n.totient := by
      intro n hn
      obtain ⟨hs,hl⟩ := mem_filter.mp hn
      refine ⟨?_,compat n hs hl⟩
      intro pn
      obtain ⟨j,hj,lt,small⟩ := cover n (st hn) pn
      have e := mt hn hj lt.le
      rw [Nat.totient_prime pn] at e
      exact small.not_ge e
    have split : L m ≤ L x + T.card := sz ▸ split_le sub mono x
    by_cases early : x < 31951
    · exact split.trans (h₁ x m px early hx T st mt good cover)
    have prime : x.Prime := px.resolve_left (by change x ≠ 1; omega)
    have u := h₂ x m prime (by omega) hx T st mt good cover
    have lt : x < m := lt_of_le_of_ne hx (fun e => pm (e ▸ prime))
    have v := ih x lt
    have w := Nat.monotone_primeCounting hx
    omega

/-- Concatenate a prefix and a compatible suffix. -/
lemma concatenate {x y : ℕ} (xy : x ≤ y) {S T : Finset ℕ}
    (s : S ⊆ Icc 1 x) (t : T ⊆ Ioc x y) (ms : MonotoneOn Nat.totient (S : Set ℕ))
    (mt : MonotoneOn Nat.totient (T : Set ℕ))
    (cross : ∀ a ∈ S, ∀ b ∈ T, a.totient ≤ b.totient) :
    S.card + T.card ≤ L y := by
  have dis : Disjoint S T := by
    apply disjoint_left.mpr
    intro a ha hb
    exact (mem_Ioc.mp (t hb)).1.not_ge (mem_Icc.mp (s ha)).2
  rw [← card_union_of_disjoint dis]
  apply lower_from
  · intro a ha
    rcases mem_union.mp ha with h|h
    · obtain ⟨l,u⟩ := mem_Icc.mp (s h)
      exact mem_Icc.mpr ⟨l,u.trans xy⟩
    · obtain ⟨l,u⟩ := mem_Ioc.mp (t h)
      exact mem_Icc.mpr ⟨by omega,u⟩
  · intro a ha b hb ab
    rcases mem_union.mp ha with h|h <;> rcases mem_union.mp hb with j|j
    · exact ms h j ab
    · exact cross a h b j
    · exact ((mem_Ioc.mp (t h)).1.not_ge (ab.trans (mem_Icc.mp (s j)).2)).elim
    · exact mt h j ab

/-- Appending all new primes preserves the excess over prime counting. -/
lemma extend {x y : ℕ} (xy : x ≤ y) :
    L x + y.primeCounting ≤ L y + x.primeCounting := by
  obtain ⟨S,s,ms,sz⟩ := realized x
  let T := y.primesLE \ x.primesLE
  have st (a : ℕ) (ha : a ∈ T) : x < a ∧ a ≤ y ∧ a.Prime := by
    obtain ⟨u,v⟩ := mem_sdiff.mp ha
    obtain ⟨ay,pa⟩ := Nat.mem_primesLE.mp u
    exact ⟨lt_of_not_ge fun h => v (Nat.mem_primesLE.mpr ⟨h,pa⟩),ay,pa⟩
  have t : T ⊆ Ioc x y := fun a ha =>
    mem_Ioc.mpr ⟨(st a ha).1,(st a ha).2.1⟩
  have mt : MonotoneOn Nat.totient (T : Set ℕ) := by
    intro a ha b hb ab
    rw [Nat.totient_prime (st a ha).2.2, Nat.totient_prime (st b hb).2.2]
    omega
  have h : S.card + T.card ≤ L y := by
    apply concatenate xy s t ms mt
    intro a ha b hb
    rw [Nat.totient_prime (st b hb).2.2]
    have := (mem_Icc.mp (s ha)).2
    have := (st b hb).1
    have := Nat.totient_le a
    omega
  have card : T.card + x.primeCounting = y.primeCounting := by
    rw [← Nat.primesLE_card_eq_primeCounting, ← Nat.primesLE_card_eq_primeCounting]
    exact card_sdiff_add_card_eq_card (Nat.primesLE_mono xy)
  omega

/-- This half of the conjecture holds for every integer from 31951 on. -/
theorem lower {m : ℕ} (hm : 31951 ≤ m) : m.primeCounting + 64 ≤ L m := by
  obtain ⟨S,s,ms,sz⟩ := base_chain
  have h := lower_from S s ms
  have e := extend hm
  rw [count31951] at e
  omega

/-- A bound along even powers of ten alone implies the uniform upper bound. -/
lemma all_upper (h : OMA.R_oeis_a365474_R1.H1) (m : ℕ) :
    L m ≤ m.primeCounting + 64 := by
  have z : a (2*(m+3)) = Nat.primeCounting (10 ^ (2*(m+3))) + 64 :=
    h _ (by omega) (by omega)
  unfold a at z
  have t : m ≤ 10 ^ (2*(m+3)) :=
    (Nat.lt_two_pow_self (n := m)).le.trans ((Nat.pow_le_pow_left (by decide : 2 ≤ 10) m).trans
      (Nat.pow_le_pow_right (by decide) (by omega)))
  have v := extend t
  rw [z] at v
  omega

lemma block_cost (h : OMA.R_oeis_a365474_R1.H1) {x y : ℕ} (xy : x ≤ y)
    {T : Finset ℕ} (t : T ⊆ Ioc x y) (mt : MonotoneOn Nat.totient (T : Set ℕ))
    (good : ∀ n ∈ T, ¬n.Prime ∧ x - 1 ≤ n.totient) :
    L x + T.card ≤ y.primeCounting + 64 := by
  obtain ⟨S,s,ms,sz⟩ := realized x
  have b : S.card + T.card ≤ L y := by
    apply concatenate xy s t ms mt
    intro a ha b hb
    have hx := mem_Icc.mp (s ha)
    have ht := mem_Ioc.mp (t hb)
    have low := (good b hb).2
    by_cases one : a = 1
    · rw [one, Nat.totient_one]
      exact Nat.totient_pos.mpr (by omega)
    · have := Nat.totient_lt a (by omega)
      omega
  rw [← sz]
  exact b.trans (all_upper h y)

/-- Neither of the two local tests asks for anything stronger. -/
lemma necessary (h : OMA.R_oeis_a365474_R1.H1) : H1 ∧ H2 := by
  constructor
  · intro x y _ _ xy T t mt good _
    exact block_cost h xy t mt good
  · intro x y _ hx xy T t mt good _
    have b := block_cost h xy t mt good
    have c := lower hx
    omega

theorem main : H1 → H2 → OMA.R_oeis_a365474_R1.H1 := by
  intro h₁ h₂ n _ hn
  have big : 31951 ≤ 10 ^ n :=
    le_trans (by decide : 31951 ≤ (10:ℕ)^5) (Nat.pow_le_pow_right (by decide) hn)
  exact le_antisymm (upper h₁ h₂ _) (lower big)

end OMA.R_oeis_a365474_R1_H1_R1
