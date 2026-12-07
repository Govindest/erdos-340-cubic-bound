module

public import ChunkLemmas
public import CountShard0
public import CountShard1
public import CountShard2
public import CountShard3
public import CountShard4
public import CountShard5
public import CountShard6
public import CountShard7

@[expose] public section

namespace MathLab.Sidon.Strong

private theorem tail_1480 : countFastChunk 1480 20 = 2779 := by
  exact chunk_1480

private theorem tail_1460 : countFastChunk 1460 40 = 15491 := by
  simpa only [show 20 + 20 = 40 by decide,
    show 1460 + 20 = 1480 by decide, chunk_1460,
    tail_1480, show 12712 + 2779 = 15491 by decide] using
    (countFastChunk_append 1460 20 20)

private theorem tail_1440 : countFastChunk 1440 60 = 39061 := by
  simpa only [show 20 + 40 = 60 by decide,
    show 1440 + 20 = 1460 by decide, chunk_1440,
    tail_1460, show 23570 + 15491 = 39061 by decide] using
    (countFastChunk_append 1440 20 40)

private theorem tail_1420 : countFastChunk 1420 80 = 74697 := by
  simpa only [show 20 + 60 = 80 by decide,
    show 1420 + 20 = 1440 by decide, chunk_1420,
    tail_1440, show 35636 + 39061 = 74697 by decide] using
    (countFastChunk_append 1420 20 60)

private theorem tail_1400 : countFastChunk 1400 100 = 121586 := by
  simpa only [show 20 + 80 = 100 by decide,
    show 1400 + 20 = 1420 by decide, chunk_1400,
    tail_1420, show 46889 + 74697 = 121586 by decide] using
    (countFastChunk_append 1400 20 80)

private theorem tail_1380 : countFastChunk 1380 120 = 179756 := by
  simpa only [show 20 + 100 = 120 by decide,
    show 1380 + 20 = 1400 by decide, chunk_1380,
    tail_1400, show 58170 + 121586 = 179756 by decide] using
    (countFastChunk_append 1380 20 100)

private theorem tail_1360 : countFastChunk 1360 140 = 250300 := by
  simpa only [show 20 + 120 = 140 by decide,
    show 1360 + 20 = 1380 by decide, chunk_1360,
    tail_1380, show 70544 + 179756 = 250300 by decide] using
    (countFastChunk_append 1360 20 120)

private theorem tail_1340 : countFastChunk 1340 160 = 336221 := by
  simpa only [show 20 + 140 = 160 by decide,
    show 1340 + 20 = 1360 by decide, chunk_1340,
    tail_1360, show 85921 + 250300 = 336221 by decide] using
    (countFastChunk_append 1340 20 140)

private theorem tail_1320 : countFastChunk 1320 180 = 434263 := by
  simpa only [show 20 + 160 = 180 by decide,
    show 1320 + 20 = 1340 by decide, chunk_1320,
    tail_1340, show 98042 + 336221 = 434263 by decide] using
    (countFastChunk_append 1320 20 160)

private theorem tail_1300 : countFastChunk 1300 200 = 548352 := by
  simpa only [show 20 + 180 = 200 by decide,
    show 1300 + 20 = 1320 by decide, chunk_1300,
    tail_1320, show 114089 + 434263 = 548352 by decide] using
    (countFastChunk_append 1300 20 180)

private theorem tail_1280 : countFastChunk 1280 220 = 678218 := by
  simpa only [show 20 + 200 = 220 by decide,
    show 1280 + 20 = 1300 by decide, chunk_1280,
    tail_1300, show 129866 + 548352 = 678218 by decide] using
    (countFastChunk_append 1280 20 200)

private theorem tail_1260 : countFastChunk 1260 240 = 827827 := by
  simpa only [show 20 + 220 = 240 by decide,
    show 1260 + 20 = 1280 by decide, chunk_1260,
    tail_1280, show 149609 + 678218 = 827827 by decide] using
    (countFastChunk_append 1260 20 220)

private theorem tail_1240 : countFastChunk 1240 260 = 998449 := by
  simpa only [show 20 + 240 = 260 by decide,
    show 1240 + 20 = 1260 by decide, chunk_1240,
    tail_1260, show 170622 + 827827 = 998449 by decide] using
    (countFastChunk_append 1240 20 240)

private theorem tail_1220 : countFastChunk 1220 280 = 1197834 := by
  simpa only [show 20 + 260 = 280 by decide,
    show 1220 + 20 = 1240 by decide, chunk_1220,
    tail_1240, show 199385 + 998449 = 1197834 by decide] using
    (countFastChunk_append 1220 20 260)

private theorem tail_1200 : countFastChunk 1200 300 = 1445189 := by
  simpa only [show 20 + 280 = 300 by decide,
    show 1200 + 20 = 1220 by decide, chunk_1200,
    tail_1220, show 247355 + 1197834 = 1445189 by decide] using
    (countFastChunk_append 1200 20 280)

private theorem tail_1180 : countFastChunk 1180 320 = 2922880 := by
  simpa only [show 20 + 300 = 320 by decide,
    show 1180 + 20 = 1200 by decide, chunk_1180,
    tail_1200, show 1477691 + 1445189 = 2922880 by decide] using
    (countFastChunk_append 1180 20 300)

private theorem tail_1160 : countFastChunk 1160 340 = 5003890 := by
  simpa only [show 20 + 320 = 340 by decide,
    show 1160 + 20 = 1180 by decide, chunk_1160,
    tail_1180, show 2081010 + 2922880 = 5003890 by decide] using
    (countFastChunk_append 1160 20 320)

private theorem tail_1140 : countFastChunk 1140 360 = 7218014 := by
  simpa only [show 20 + 340 = 360 by decide,
    show 1140 + 20 = 1160 by decide, chunk_1140,
    tail_1160, show 2214124 + 5003890 = 7218014 by decide] using
    (countFastChunk_append 1140 20 340)

private theorem tail_1120 : countFastChunk 1120 380 = 9563794 := by
  simpa only [show 20 + 360 = 380 by decide,
    show 1120 + 20 = 1140 by decide, chunk_1120,
    tail_1140, show 2345780 + 7218014 = 9563794 by decide] using
    (countFastChunk_append 1120 20 360)

private theorem tail_1100 : countFastChunk 1100 400 = 12039668 := by
  simpa only [show 20 + 380 = 400 by decide,
    show 1100 + 20 = 1120 by decide, chunk_1100,
    tail_1120, show 2475874 + 9563794 = 12039668 by decide] using
    (countFastChunk_append 1100 20 380)

private theorem tail_1080 : countFastChunk 1080 420 = 14645611 := by
  simpa only [show 20 + 400 = 420 by decide,
    show 1080 + 20 = 1100 by decide, chunk_1080,
    tail_1100, show 2605943 + 12039668 = 14645611 by decide] using
    (countFastChunk_append 1080 20 400)

private theorem tail_1060 : countFastChunk 1060 440 = 17379760 := by
  simpa only [show 20 + 420 = 440 by decide,
    show 1060 + 20 = 1080 by decide, chunk_1060,
    tail_1080, show 2734149 + 14645611 = 17379760 by decide] using
    (countFastChunk_append 1060 20 420)

private theorem tail_1040 : countFastChunk 1040 460 = 20241950 := by
  simpa only [show 20 + 440 = 460 by decide,
    show 1040 + 20 = 1060 by decide, chunk_1040,
    tail_1060, show 2862190 + 17379760 = 20241950 by decide] using
    (countFastChunk_append 1040 20 440)

private theorem tail_1020 : countFastChunk 1020 480 = 23229758 := by
  simpa only [show 20 + 460 = 480 by decide,
    show 1020 + 20 = 1040 by decide, chunk_1020,
    tail_1040, show 2987808 + 20241950 = 23229758 by decide] using
    (countFastChunk_append 1020 20 460)

private theorem tail_1000 : countFastChunk 1000 500 = 26342128 := by
  simpa only [show 20 + 480 = 500 by decide,
    show 1000 + 20 = 1020 by decide, chunk_1000,
    tail_1020, show 3112370 + 23229758 = 26342128 by decide] using
    (countFastChunk_append 1000 20 480)

private theorem tail_980 : countFastChunk 980 520 = 29577461 := by
  simpa only [show 20 + 500 = 520 by decide,
    show 980 + 20 = 1000 by decide, chunk_980,
    tail_1000, show 3235333 + 26342128 = 29577461 by decide] using
    (countFastChunk_append 980 20 500)

private theorem tail_960 : countFastChunk 960 540 = 32933683 := by
  simpa only [show 20 + 520 = 540 by decide,
    show 960 + 20 = 980 by decide, chunk_960,
    tail_980, show 3356222 + 29577461 = 32933683 by decide] using
    (countFastChunk_append 960 20 520)

private theorem tail_940 : countFastChunk 940 560 = 36409542 := by
  simpa only [show 20 + 540 = 560 by decide,
    show 940 + 20 = 960 by decide, chunk_940,
    tail_960, show 3475859 + 32933683 = 36409542 by decide] using
    (countFastChunk_append 940 20 540)

private theorem tail_920 : countFastChunk 920 580 = 40001907 := by
  simpa only [show 20 + 560 = 580 by decide,
    show 920 + 20 = 940 by decide, chunk_920,
    tail_940, show 3592365 + 36409542 = 40001907 by decide] using
    (countFastChunk_append 920 20 560)

private theorem tail_900 : countFastChunk 900 600 = 43709233 := by
  simpa only [show 20 + 580 = 600 by decide,
    show 900 + 20 = 920 by decide, chunk_900,
    tail_920, show 3707326 + 40001907 = 43709233 by decide] using
    (countFastChunk_append 900 20 580)

private theorem tail_880 : countFastChunk 880 620 = 47529324 := by
  simpa only [show 20 + 600 = 620 by decide,
    show 880 + 20 = 900 by decide, chunk_880,
    tail_900, show 3820091 + 43709233 = 47529324 by decide] using
    (countFastChunk_append 880 20 600)

private theorem tail_860 : countFastChunk 860 640 = 51459554 := by
  simpa only [show 20 + 620 = 640 by decide,
    show 860 + 20 = 880 by decide, chunk_860,
    tail_880, show 3930230 + 47529324 = 51459554 by decide] using
    (countFastChunk_append 860 20 620)

private theorem tail_840 : countFastChunk 840 660 = 55497153 := by
  simpa only [show 20 + 640 = 660 by decide,
    show 840 + 20 = 860 by decide, chunk_840,
    tail_860, show 4037599 + 51459554 = 55497153 by decide] using
    (countFastChunk_append 840 20 640)

private theorem tail_820 : countFastChunk 820 680 = 59639343 := by
  simpa only [show 20 + 660 = 680 by decide,
    show 820 + 20 = 840 by decide, chunk_820,
    tail_840, show 4142190 + 55497153 = 59639343 by decide] using
    (countFastChunk_append 820 20 660)

private theorem tail_800 : countFastChunk 800 700 = 63884074 := by
  simpa only [show 20 + 680 = 700 by decide,
    show 800 + 20 = 820 by decide, chunk_800,
    tail_820, show 4244731 + 59639343 = 63884074 by decide] using
    (countFastChunk_append 800 20 680)

private theorem tail_780 : countFastChunk 780 720 = 68227804 := by
  simpa only [show 20 + 700 = 720 by decide,
    show 780 + 20 = 800 by decide, chunk_780,
    tail_800, show 4343730 + 63884074 = 68227804 by decide] using
    (countFastChunk_append 780 20 700)

private theorem tail_760 : countFastChunk 760 740 = 72668514 := by
  simpa only [show 20 + 720 = 740 by decide,
    show 760 + 20 = 780 by decide, chunk_760,
    tail_780, show 4440710 + 68227804 = 72668514 by decide] using
    (countFastChunk_append 760 20 720)

private theorem tail_740 : countFastChunk 740 760 = 77202060 := by
  simpa only [show 20 + 740 = 760 by decide,
    show 740 + 20 = 760 by decide, chunk_740,
    tail_760, show 4533546 + 72668514 = 77202060 by decide] using
    (countFastChunk_append 740 20 740)

private theorem tail_720 : countFastChunk 720 780 = 81826178 := by
  simpa only [show 20 + 760 = 780 by decide,
    show 720 + 20 = 740 by decide, chunk_720,
    tail_740, show 4624118 + 77202060 = 81826178 by decide] using
    (countFastChunk_append 720 20 760)

private theorem tail_700 : countFastChunk 700 800 = 86538412 := by
  simpa only [show 20 + 780 = 800 by decide,
    show 700 + 20 = 720 by decide, chunk_700,
    tail_720, show 4712234 + 81826178 = 86538412 by decide] using
    (countFastChunk_append 700 20 780)

private theorem tail_680 : countFastChunk 680 820 = 91333224 := by
  simpa only [show 20 + 800 = 820 by decide,
    show 680 + 20 = 700 by decide, chunk_680,
    tail_700, show 4794812 + 86538412 = 91333224 by decide] using
    (countFastChunk_append 680 20 800)

private theorem tail_660 : countFastChunk 660 840 = 96208729 := by
  simpa only [show 20 + 820 = 840 by decide,
    show 660 + 20 = 680 by decide, chunk_660,
    tail_680, show 4875505 + 91333224 = 96208729 by decide] using
    (countFastChunk_append 660 20 820)

private theorem tail_640 : countFastChunk 640 860 = 101161478 := by
  simpa only [show 20 + 840 = 860 by decide,
    show 640 + 20 = 660 by decide, chunk_640,
    tail_660, show 4952749 + 96208729 = 101161478 by decide] using
    (countFastChunk_append 640 20 840)

private theorem tail_620 : countFastChunk 620 880 = 106188570 := by
  simpa only [show 20 + 860 = 880 by decide,
    show 620 + 20 = 640 by decide, chunk_620,
    tail_640, show 5027092 + 101161478 = 106188570 by decide] using
    (countFastChunk_append 620 20 860)

private theorem tail_600 : countFastChunk 600 900 = 111287015 := by
  simpa only [show 20 + 880 = 900 by decide,
    show 600 + 20 = 620 by decide, chunk_600,
    tail_620, show 5098445 + 106188570 = 111287015 by decide] using
    (countFastChunk_append 600 20 880)

private theorem tail_580 : countFastChunk 580 920 = 116452831 := by
  simpa only [show 20 + 900 = 920 by decide,
    show 580 + 20 = 600 by decide, chunk_580,
    tail_600, show 5165816 + 111287015 = 116452831 by decide] using
    (countFastChunk_append 580 20 900)

private theorem tail_560 : countFastChunk 560 940 = 121682453 := by
  simpa only [show 20 + 920 = 940 by decide,
    show 560 + 20 = 580 by decide, chunk_560,
    tail_580, show 5229622 + 116452831 = 121682453 by decide] using
    (countFastChunk_append 560 20 920)

private theorem tail_540 : countFastChunk 540 960 = 126973930 := by
  simpa only [show 20 + 940 = 960 by decide,
    show 540 + 20 = 560 by decide, chunk_540,
    tail_560, show 5291477 + 121682453 = 126973930 by decide] using
    (countFastChunk_append 540 20 940)

private theorem tail_520 : countFastChunk 520 980 = 132323673 := by
  simpa only [show 20 + 960 = 980 by decide,
    show 520 + 20 = 540 by decide, chunk_520,
    tail_540, show 5349743 + 126973930 = 132323673 by decide] using
    (countFastChunk_append 520 20 960)

private theorem tail_500 : countFastChunk 500 1000 = 137728250 := by
  simpa only [show 20 + 980 = 1000 by decide,
    show 500 + 20 = 520 by decide, chunk_500,
    tail_520, show 5404577 + 132323673 = 137728250 by decide] using
    (countFastChunk_append 500 20 980)

private theorem tail_480 : countFastChunk 480 1020 = 143185060 := by
  simpa only [show 20 + 1000 = 1020 by decide,
    show 480 + 20 = 500 by decide, chunk_480,
    tail_500, show 5456810 + 137728250 = 143185060 by decide] using
    (countFastChunk_append 480 20 1000)

private theorem tail_460 : countFastChunk 460 1040 = 148690512 := by
  simpa only [show 20 + 1020 = 1040 by decide,
    show 460 + 20 = 480 by decide, chunk_460,
    tail_480, show 5505452 + 143185060 = 148690512 by decide] using
    (countFastChunk_append 460 20 1020)

private theorem tail_440 : countFastChunk 440 1060 = 154241763 := by
  simpa only [show 20 + 1040 = 1060 by decide,
    show 440 + 20 = 460 by decide, chunk_440,
    tail_460, show 5551251 + 148690512 = 154241763 by decide] using
    (countFastChunk_append 440 20 1040)

private theorem tail_420 : countFastChunk 420 1080 = 159836719 := by
  simpa only [show 20 + 1060 = 1080 by decide,
    show 420 + 20 = 440 by decide, chunk_420,
    tail_440, show 5594956 + 154241763 = 159836719 by decide] using
    (countFastChunk_append 420 20 1060)

private theorem tail_400 : countFastChunk 400 1100 = 165472885 := by
  simpa only [show 20 + 1080 = 1100 by decide,
    show 400 + 20 = 420 by decide, chunk_400,
    tail_420, show 5636166 + 159836719 = 165472885 by decide] using
    (countFastChunk_append 400 20 1080)

private theorem tail_380 : countFastChunk 380 1120 = 171147171 := by
  simpa only [show 20 + 1100 = 1120 by decide,
    show 380 + 20 = 400 by decide, chunk_380,
    tail_400, show 5674286 + 165472885 = 171147171 by decide] using
    (countFastChunk_append 380 20 1100)

private theorem tail_360 : countFastChunk 360 1140 = 176855619 := by
  simpa only [show 20 + 1120 = 1140 by decide,
    show 360 + 20 = 380 by decide, chunk_360,
    tail_380, show 5708448 + 171147171 = 176855619 by decide] using
    (countFastChunk_append 360 20 1120)

private theorem tail_340 : countFastChunk 340 1160 = 182598157 := by
  simpa only [show 20 + 1140 = 1160 by decide,
    show 340 + 20 = 360 by decide, chunk_340,
    tail_360, show 5742538 + 176855619 = 182598157 by decide] using
    (countFastChunk_append 340 20 1140)

private theorem tail_320 : countFastChunk 320 1180 = 188370361 := by
  simpa only [show 20 + 1160 = 1180 by decide,
    show 320 + 20 = 340 by decide, chunk_320,
    tail_340, show 5772204 + 182598157 = 188370361 by decide] using
    (countFastChunk_append 320 20 1160)

private theorem tail_300 : countFastChunk 300 1200 = 194170977 := by
  simpa only [show 20 + 1180 = 1200 by decide,
    show 300 + 20 = 320 by decide, chunk_300,
    tail_320, show 5800616 + 188370361 = 194170977 by decide] using
    (countFastChunk_append 300 20 1180)

private theorem tail_280 : countFastChunk 280 1220 = 199997803 := by
  simpa only [show 20 + 1200 = 1220 by decide,
    show 280 + 20 = 300 by decide, chunk_280,
    tail_300, show 5826826 + 194170977 = 199997803 by decide] using
    (countFastChunk_append 280 20 1200)

private theorem tail_260 : countFastChunk 260 1240 = 205849018 := by
  simpa only [show 20 + 1220 = 1240 by decide,
    show 260 + 20 = 280 by decide, chunk_260,
    tail_280, show 5851215 + 199997803 = 205849018 by decide] using
    (countFastChunk_append 260 20 1220)

private theorem tail_240 : countFastChunk 240 1260 = 211721398 := by
  simpa only [show 20 + 1240 = 1260 by decide,
    show 240 + 20 = 260 by decide, chunk_240,
    tail_260, show 5872380 + 205849018 = 211721398 by decide] using
    (countFastChunk_append 240 20 1240)

private theorem tail_220 : countFastChunk 220 1280 = 217615964 := by
  simpa only [show 20 + 1260 = 1280 by decide,
    show 220 + 20 = 240 by decide, chunk_220,
    tail_240, show 5894566 + 211721398 = 217615964 by decide] using
    (countFastChunk_append 220 20 1260)

private theorem tail_200 : countFastChunk 200 1300 = 223528590 := by
  simpa only [show 20 + 1280 = 1300 by decide,
    show 200 + 20 = 220 by decide, chunk_200,
    tail_220, show 5912626 + 217615964 = 223528590 by decide] using
    (countFastChunk_append 200 20 1280)

private theorem tail_180 : countFastChunk 180 1320 = 229459586 := by
  simpa only [show 20 + 1300 = 1320 by decide,
    show 180 + 20 = 200 by decide, chunk_180,
    tail_200, show 5930996 + 223528590 = 229459586 by decide] using
    (countFastChunk_append 180 20 1300)

private theorem tail_160 : countFastChunk 160 1340 = 235402988 := by
  simpa only [show 20 + 1320 = 1340 by decide,
    show 160 + 20 = 180 by decide, chunk_160,
    tail_180, show 5943402 + 229459586 = 235402988 by decide] using
    (countFastChunk_append 160 20 1320)

private theorem tail_140 : countFastChunk 140 1360 = 241366478 := by
  simpa only [show 20 + 1340 = 1360 by decide,
    show 140 + 20 = 160 by decide, chunk_140,
    tail_160, show 5963490 + 235402988 = 241366478 by decide] using
    (countFastChunk_append 140 20 1340)

private theorem tail_120 : countFastChunk 120 1380 = 247343824 := by
  simpa only [show 20 + 1360 = 1380 by decide,
    show 120 + 20 = 140 by decide, chunk_120,
    tail_140, show 5977346 + 241366478 = 247343824 by decide] using
    (countFastChunk_append 120 20 1360)

private theorem tail_100 : countFastChunk 100 1400 = 253332436 := by
  simpa only [show 20 + 1380 = 1400 by decide,
    show 100 + 20 = 120 by decide, chunk_100,
    tail_120, show 5988612 + 247343824 = 253332436 by decide] using
    (countFastChunk_append 100 20 1380)

private theorem tail_80 : countFastChunk 80 1420 = 259331996 := by
  simpa only [show 20 + 1400 = 1420 by decide,
    show 80 + 20 = 100 by decide, chunk_80,
    tail_100, show 5999560 + 253332436 = 259331996 by decide] using
    (countFastChunk_append 80 20 1400)

private theorem tail_60 : countFastChunk 60 1440 = 265342056 := by
  simpa only [show 20 + 1420 = 1440 by decide,
    show 60 + 20 = 80 by decide, chunk_60,
    tail_80, show 6010060 + 259331996 = 265342056 by decide] using
    (countFastChunk_append 60 20 1420)

private theorem tail_40 : countFastChunk 40 1460 = 271362516 := by
  simpa only [show 20 + 1440 = 1460 by decide,
    show 40 + 20 = 60 by decide, chunk_40,
    tail_60, show 6020460 + 265342056 = 271362516 by decide] using
    (countFastChunk_append 40 20 1440)

private theorem tail_20 : countFastChunk 20 1480 = 277393376 := by
  simpa only [show 20 + 1460 = 1480 by decide,
    show 20 + 20 = 40 by decide, chunk_20,
    tail_40, show 6030860 + 271362516 = 277393376 by decide] using
    (countFastChunk_append 20 20 1460)

private theorem tail_0 : countFastChunk 0 1500 = 283434636 := by
  simpa only [show 20 + 1480 = 1500 by decide,
    show 0 + 20 = 20 by decide, chunk_0,
    tail_20, show 6041260 + 277393376 = 283434636 by decide] using
    (countFastChunk_append 0 20 1480)

theorem feasibleBins_card_exact : feasibleBins.card = 283434636 := by
  rw [feasibleBins_count]
  exact tail_0

#print axioms feasibleBins_card_exact

end MathLab.Sidon.Strong
