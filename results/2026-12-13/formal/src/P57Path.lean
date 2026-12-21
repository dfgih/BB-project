import P57Base
import BackPath
namespace BB.Cut.P57B
set_option maxRecDepth 9000
def warmWord : W := [true,false,true,true,false,true,false,true,false,false,true,false,true,false]
theorem path94 : Path [] 26 26 := .terminal 26
theorem path93 : Path [true] 25 26 :=
  .step (w:=[]) (j:=26) (.root .nil 25) path94
theorem path92 : Path [true,false] 24 26 :=
  .step (w:=[true]) (j:=25) (.close [true] 24) path93
theorem path91 : Path [true,false,true] 23 26 :=
  .step (w:=[true,false]) (j:=24) (.root (.snoc .nil .nil) 23) path92
theorem path90 : Path [true,false,true,false] 22 26 :=
  .step (w:=[true,false,true]) (j:=23) (.close [true,false,true] 22) path91
theorem path89 : Path [true,false,true,false,true] 21 26 :=
  .step (w:=[true,false,true,false]) (j:=22) (.root (.snoc (.snoc .nil .nil) .nil) 21) path90
theorem path88 : Path [true,false,true,false,true,false] 20 26 :=
  .step (w:=[true,false,true,false,true]) (j:=21) (.close [true,false,true,false,true] 20) path89
theorem path87 : Path [true,false,true,false,true,false,true] 19 26 :=
  .step (w:=[true,false,true,false,true,false]) (j:=20) (.root (.snoc (.snoc (.snoc .nil .nil) .nil) .nil) 19) path88
theorem path86 : Path [true,false,true,false,true,false,true,false] 18 26 :=
  .step (w:=[true,false,true,false,true,false,true]) (j:=19) (.close [true,false,true,false,true,false,true] 18) path87
theorem path85 : Path [true,false,true,false,true,false,true,false,true] 17 26 :=
  .step (w:=[true,false,true,false,true,false,true,false]) (j:=18) (.root (.snoc (.snoc (.snoc (.snoc .nil .nil) .nil) .nil) .nil) 17) path86
theorem path84 : Path [true,false,true,false,true,false,true,false,true,false] 16 26 :=
  .step (w:=[true,false,true,false,true,false,true,false,true]) (j:=17) (.close [true,false,true,false,true,false,true,false,true] 16) path85
theorem path83 : Path [true,false,true,false,true,false,true,false,true,false,true] 15 26 :=
  .step (w:=[true,false,true,false,true,false,true,false,true,false]) (j:=16) (.root (.snoc (.snoc (.snoc (.snoc (.snoc .nil .nil) .nil) .nil) .nil) .nil) 15) path84
theorem path82 : Path [true,false,true,false,true,false,true,false,true,false,true,false] 14 26 :=
  .step (w:=[true,false,true,false,true,false,true,false,true,false,true]) (j:=15) (.close [true,false,true,false,true,false,true,false,true,false,true] 14) path83
theorem path81 : Path [true,false,true,false,true,false,true,false,true,false,true,false,true] 13 26 :=
  .step (w:=[true,false,true,false,true,false,true,false,true,false,true,false]) (j:=14) (.root (.snoc (.snoc (.snoc (.snoc (.snoc (.snoc .nil .nil) .nil) .nil) .nil) .nil) .nil) 13) path82
theorem path80 : Path [true,false,true,false,true,false,true,false,true,false,true,false,true,false] 12 26 :=
  .step (w:=[true,false,true,false,true,false,true,false,true,false,true,false,true]) (j:=13) (.close [true,false,true,false,true,false,true,false,true,false,true,false,true] 12) path81
theorem path79 : Path [true,false,true,false,true,false,true,false,true,false,true,false,true,false,true] 11 26 :=
  .step (w:=[true,false,true,false,true,false,true,false,true,false,true,false,true,false]) (j:=12) (.root (.snoc (.snoc (.snoc (.snoc (.snoc (.snoc (.snoc .nil .nil) .nil) .nil) .nil) .nil) .nil) .nil) 11) path80
theorem path78 : Path [true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false] 10 26 :=
  .step (w:=[true,false,true,false,true,false,true,false,true,false,true,false,true,false,true]) (j:=11) (.close [true,false,true,false,true,false,true,false,true,false,true,false,true,false,true] 10) path79
theorem path77 : Path [true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true] 9 26 :=
  .step (w:=[true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false]) (j:=10) (.root (.snoc (.snoc (.snoc (.snoc (.snoc (.snoc (.snoc (.snoc .nil .nil) .nil) .nil) .nil) .nil) .nil) .nil) .nil) 9) path78
theorem path76 : Path [true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false] 8 26 :=
  .step (w:=[true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true]) (j:=9) (.close [true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true] 8) path77
theorem path75 : Path [true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true] 7 26 :=
  .step (w:=[true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false]) (j:=8) (.root (.snoc (.snoc (.snoc (.snoc (.snoc (.snoc (.snoc (.snoc (.snoc .nil .nil) .nil) .nil) .nil) .nil) .nil) .nil) .nil) .nil) 7) path76
theorem path74 : Path [true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false] 6 26 :=
  .step (w:=[true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true]) (j:=7) (.close [true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true] 6) path75
theorem path73 : Path [true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true] 5 26 :=
  .step (w:=[true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false]) (j:=6) (.root (.snoc (.snoc (.snoc (.snoc (.snoc (.snoc (.snoc (.snoc (.snoc (.snoc .nil .nil) .nil) .nil) .nil) .nil) .nil) .nil) .nil) .nil) .nil) 5) path74
theorem path72 : Path [true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false] 4 26 :=
  .step (w:=[true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true]) (j:=5) (.close [true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true] 4) path73
theorem path71 : Path [true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true] 3 26 :=
  .step (w:=[true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false]) (j:=4) (.root (.snoc (.snoc (.snoc (.snoc (.snoc (.snoc (.snoc (.snoc (.snoc (.snoc (.snoc .nil .nil) .nil) .nil) .nil) .nil) .nil) .nil) .nil) .nil) .nil) .nil) 3) path72
theorem path70 : Path [true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false] 2 26 :=
  .step (w:=[true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true]) (j:=3) (.close [true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true] 2) path71
theorem path69 : Path [true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true] 1 26 :=
  .step (w:=[true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false]) (j:=2) (.root (.snoc (.snoc (.snoc (.snoc (.snoc (.snoc (.snoc (.snoc (.snoc (.snoc (.snoc (.snoc .nil .nil) .nil) .nil) .nil) .nil) .nil) .nil) .nil) .nil) .nil) .nil) .nil) 1) path70
theorem path68 : Path [true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false] 0 26 :=
  .step (w:=[true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true]) (j:=1) (.close [true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true] 0) path69
theorem path67 : Path [true,false,true,true] 20 26 :=
  .step (w:=[true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false]) (j:=0) (.child [true] 0 .nil 20 (w:=[false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false]) (copyClose (v:=[false,true,false,true]) (a:=[false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true]) (b:=[true,false,true]) rfl (by decide))) path68
theorem path66 : Path [true,false,true,true,false] 19 26 :=
  .step (w:=[true,false,true,true]) (j:=20) (.close [true,false,true,true] 19) path67
theorem path65 : Path [true,false,true,true,false,false] 18 26 :=
  .step (w:=[true,false,true,true,false]) (j:=19) (.close [true,false,true,true,false] 18) path66
theorem path64 : Path [true,false,true,true,false,false,true] 17 26 :=
  .step (w:=[true,false,true,true,false,false]) (j:=18) (.root (.snoc (.snoc .nil .nil) (.snoc .nil .nil)) 17) path65
theorem path63 : Path [true,false,true,true,false,false,true,false] 16 26 :=
  .step (w:=[true,false,true,true,false,false,true]) (j:=17) (.close [true,false,true,true,false,false,true] 16) path64
theorem path62 : Path [true,false,true,true,false,false,true,false,true] 15 26 :=
  .step (w:=[true,false,true,true,false,false,true,false]) (j:=16) (.root (.snoc (.snoc (.snoc .nil .nil) (.snoc .nil .nil)) .nil) 15) path63
theorem path61 : Path [true,false,true,true,false,false,true,false,true,false] 14 26 :=
  .step (w:=[true,false,true,true,false,false,true,false,true]) (j:=15) (.close [true,false,true,true,false,false,true,false,true] 14) path62
theorem path60 : Path [true,false,true,true,false,false,true,false,true,false,true] 13 26 :=
  .step (w:=[true,false,true,true,false,false,true,false,true,false]) (j:=14) (.root (.snoc (.snoc (.snoc (.snoc .nil .nil) (.snoc .nil .nil)) .nil) .nil) 13) path61
theorem path59 : Path [true,false,true,true,false,false,true,false,true,false,true,false] 12 26 :=
  .step (w:=[true,false,true,true,false,false,true,false,true,false,true]) (j:=13) (.close [true,false,true,true,false,false,true,false,true,false,true] 12) path60
theorem path58 : Path [true,false,true,true,false,false,true,false,true,false,true,false,true] 11 26 :=
  .step (w:=[true,false,true,true,false,false,true,false,true,false,true,false]) (j:=12) (.root (.snoc (.snoc (.snoc (.snoc (.snoc .nil .nil) (.snoc .nil .nil)) .nil) .nil) .nil) 11) path59
theorem path57 : Path [true,false,true,true,false,false,true,false,true,false,true,false,true,false] 10 26 :=
  .step (w:=[true,false,true,true,false,false,true,false,true,false,true,false,true]) (j:=11) (.close [true,false,true,true,false,false,true,false,true,false,true,false,true] 10) path58
theorem path56 : Path [true,false,true,true,false,false,true,false,true,false,true,false,true,false,true] 9 26 :=
  .step (w:=[true,false,true,true,false,false,true,false,true,false,true,false,true,false]) (j:=10) (.root (.snoc (.snoc (.snoc (.snoc (.snoc (.snoc .nil .nil) (.snoc .nil .nil)) .nil) .nil) .nil) .nil) 9) path57
theorem path55 : Path [true,false,true,true,false,false,true,false,true,false,true,false,true,false,true,false] 8 26 :=
  .step (w:=[true,false,true,true,false,false,true,false,true,false,true,false,true,false,true]) (j:=9) (.close [true,false,true,true,false,false,true,false,true,false,true,false,true,false,true] 8) path56
theorem path54 : Path [true,false,true,true,false,false,true,false,true,false,true,false,true,false,true,false,true] 7 26 :=
  .step (w:=[true,false,true,true,false,false,true,false,true,false,true,false,true,false,true,false]) (j:=8) (.root (.snoc (.snoc (.snoc (.snoc (.snoc (.snoc (.snoc .nil .nil) (.snoc .nil .nil)) .nil) .nil) .nil) .nil) .nil) 7) path55
theorem path53 : Path [true,false,true,true,false,false,true,false,true,false,true,false,true,false,true,false,true,false] 6 26 :=
  .step (w:=[true,false,true,true,false,false,true,false,true,false,true,false,true,false,true,false,true]) (j:=7) (.close [true,false,true,true,false,false,true,false,true,false,true,false,true,false,true,false,true] 6) path54
theorem path52 : Path [true,false,true,true,false,false,true,false,true,false,true,false,true,false,true,false,true,false,true] 5 26 :=
  .step (w:=[true,false,true,true,false,false,true,false,true,false,true,false,true,false,true,false,true,false]) (j:=6) (.root (.snoc (.snoc (.snoc (.snoc (.snoc (.snoc (.snoc (.snoc .nil .nil) (.snoc .nil .nil)) .nil) .nil) .nil) .nil) .nil) .nil) 5) path53
theorem path51 : Path [true,false,true,true,false,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false] 4 26 :=
  .step (w:=[true,false,true,true,false,false,true,false,true,false,true,false,true,false,true,false,true,false,true]) (j:=5) (.close [true,false,true,true,false,false,true,false,true,false,true,false,true,false,true,false,true,false,true] 4) path52
theorem path50 : Path [true,false,true,true,false,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true] 3 26 :=
  .step (w:=[true,false,true,true,false,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false]) (j:=4) (.root (.snoc (.snoc (.snoc (.snoc (.snoc (.snoc (.snoc (.snoc (.snoc .nil .nil) (.snoc .nil .nil)) .nil) .nil) .nil) .nil) .nil) .nil) .nil) 3) path51
theorem path49 : Path [true,false,true,true,false,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false] 2 26 :=
  .step (w:=[true,false,true,true,false,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true]) (j:=3) (.close [true,false,true,true,false,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true] 2) path50
theorem path48 : Path [true,false,true,true,false,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true] 1 26 :=
  .step (w:=[true,false,true,true,false,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false]) (j:=2) (.root (.snoc (.snoc (.snoc (.snoc (.snoc (.snoc (.snoc (.snoc (.snoc (.snoc .nil .nil) (.snoc .nil .nil)) .nil) .nil) .nil) .nil) .nil) .nil) .nil) .nil) 1) path49
theorem path47 : Path [true,false,true,true,false,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false] 0 26 :=
  .step (w:=[true,false,true,true,false,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true]) (j:=1) (.close [true,false,true,true,false,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true] 0) path48
theorem path46 : Path [true,false,true,true,false,false,true,false,true,true] 12 26 :=
  .step (w:=[true,false,true,true,false,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false]) (j:=0) (.child [true,false,true,true,false,false,true] 0 .nil 12 (w:=[false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false]) (copyClose (v:=[false,true,false,true]) (a:=[false,true,false,true,false,true,false,true,false,true,false,true]) (b:=[true,false,true]) rfl (by decide))) path47
theorem path45 : Path [true,false,true,true,false,false,true,false,true,true,false] 11 26 :=
  .step (w:=[true,false,true,true,false,false,true,false,true,true]) (j:=12) (.close [true,false,true,true,false,false,true,false,true,true] 11) path46
theorem path44 : Path [true,false,true,true,false,false,true,false,true,true,false,false] 10 26 :=
  .step (w:=[true,false,true,true,false,false,true,false,true,true,false]) (j:=11) (.close [true,false,true,true,false,false,true,false,true,true,false] 10) path45
theorem path43 : Path [true,false,true,true,false,false,true,false,true,true,false,false,true] 9 26 :=
  .step (w:=[true,false,true,true,false,false,true,false,true,true,false,false]) (j:=10) (.root (.snoc (.snoc (.snoc (.snoc .nil .nil) (.snoc .nil .nil)) .nil) (.snoc .nil .nil)) 9) path44
theorem path42 : Path [true,false,true,true,false,false,true,false,true,true,false,false,true,false] 8 26 :=
  .step (w:=[true,false,true,true,false,false,true,false,true,true,false,false,true]) (j:=9) (.close [true,false,true,true,false,false,true,false,true,true,false,false,true] 8) path43
theorem path41 : Path [true,false,true,true,false,false,true,false,true,true,false,false,true,false,true] 7 26 :=
  .step (w:=[true,false,true,true,false,false,true,false,true,true,false,false,true,false]) (j:=8) (.root (.snoc (.snoc (.snoc (.snoc (.snoc .nil .nil) (.snoc .nil .nil)) .nil) (.snoc .nil .nil)) .nil) 7) path42
theorem path40 : Path [true,false,true,true,false,false,true,false,true,true,false,false,true,false,true,false] 6 26 :=
  .step (w:=[true,false,true,true,false,false,true,false,true,true,false,false,true,false,true]) (j:=7) (.close [true,false,true,true,false,false,true,false,true,true,false,false,true,false,true] 6) path41
theorem path39 : Path [true,false,true,true,false,false,true,false,true,true,false,false,true,false,true,false,true] 5 26 :=
  .step (w:=[true,false,true,true,false,false,true,false,true,true,false,false,true,false,true,false]) (j:=6) (.root (.snoc (.snoc (.snoc (.snoc (.snoc (.snoc .nil .nil) (.snoc .nil .nil)) .nil) (.snoc .nil .nil)) .nil) .nil) 5) path40
theorem path38 : Path [true,false,true,true,false,false,true,false,true,true,false,false,true,false,true,false,true,false] 4 26 :=
  .step (w:=[true,false,true,true,false,false,true,false,true,true,false,false,true,false,true,false,true]) (j:=5) (.close [true,false,true,true,false,false,true,false,true,true,false,false,true,false,true,false,true] 4) path39
theorem path37 : Path [true,false,true,true,false,false,true,false,true,true,false,false,true,false,true,false,true,false,true] 3 26 :=
  .step (w:=[true,false,true,true,false,false,true,false,true,true,false,false,true,false,true,false,true,false]) (j:=4) (.root (.snoc (.snoc (.snoc (.snoc (.snoc (.snoc (.snoc .nil .nil) (.snoc .nil .nil)) .nil) (.snoc .nil .nil)) .nil) .nil) .nil) 3) path38
theorem path36 : Path [true,false,true,true,false,false,true,false,true,true,false,false,true,false,true,false,true,false,true,false] 2 26 :=
  .step (w:=[true,false,true,true,false,false,true,false,true,true,false,false,true,false,true,false,true,false,true]) (j:=3) (.close [true,false,true,true,false,false,true,false,true,true,false,false,true,false,true,false,true,false,true] 2) path37
theorem path35 : Path [true,false,true,true,false,false,true,false,true,true,false,false,true,false,true,false,true,false,true,false,true] 1 26 :=
  .step (w:=[true,false,true,true,false,false,true,false,true,true,false,false,true,false,true,false,true,false,true,false]) (j:=2) (.root (.snoc (.snoc (.snoc (.snoc (.snoc (.snoc (.snoc (.snoc .nil .nil) (.snoc .nil .nil)) .nil) (.snoc .nil .nil)) .nil) .nil) .nil) .nil) 1) path36
theorem path34 : Path [true,false,true,true,false,false,true,false,true,true,false,false,true,false,true,false,true,false,true,false,true,false] 0 26 :=
  .step (w:=[true,false,true,true,false,false,true,false,true,true,false,false,true,false,true,false,true,false,true,false,true]) (j:=1) (.close [true,false,true,true,false,false,true,false,true,true,false,false,true,false,true,false,true,false,true,false,true] 0) path35
theorem path33 : Path [true,false,true,true,false,false,true,false,true,true,false,false,true,false,true,true] 4 26 :=
  .step (w:=[true,false,true,true,false,false,true,false,true,true,false,false,true,false,true,false,true,false,true,false,true,false]) (j:=0) (.child [true,false,true,true,false,false,true,false,true,true,false,false,true] 0 .nil 4 (w:=[false,true,false,true,false,true,false,true,false]) (copyClose (v:=[false,true,false,true]) (a:=[false,true,false,true]) (b:=[true,false,true]) rfl (by decide))) path34
theorem path32 : Path [true,false,true,true,false,false,true,false,true,true,false,false,true,false,true,true,false] 3 26 :=
  .step (w:=[true,false,true,true,false,false,true,false,true,true,false,false,true,false,true,true]) (j:=4) (.close [true,false,true,true,false,false,true,false,true,true,false,false,true,false,true,true] 3) path33
theorem path31 : Path [true,false,true,true,false,false,true,false,true,true,false,false,true,false,true,true,false,false] 2 26 :=
  .step (w:=[true,false,true,true,false,false,true,false,true,true,false,false,true,false,true,true,false]) (j:=3) (.close [true,false,true,true,false,false,true,false,true,true,false,false,true,false,true,true,false] 2) path32
theorem path30 : Path [true,false,true,true,false,false,true,false,true,true,false,false,true,false,true,true,false,false,true] 1 26 :=
  .step (w:=[true,false,true,true,false,false,true,false,true,true,false,false,true,false,true,true,false,false]) (j:=2) (.root (.snoc (.snoc (.snoc (.snoc (.snoc (.snoc .nil .nil) (.snoc .nil .nil)) .nil) (.snoc .nil .nil)) .nil) (.snoc .nil .nil)) 1) path31
theorem path29 : Path [true,false,true,true,false,false,true,false,true,true,false,false,true,false,true,true,false,false,true,false] 0 26 :=
  .step (w:=[true,false,true,true,false,false,true,false,true,true,false,false,true,false,true,true,false,false,true]) (j:=1) (.close [true,false,true,true,false,false,true,false,true,true,false,false,true,false,true,true,false,false,true] 0) path30
theorem path28 : Path [true,false,true,true,false,true] 12 26 :=
  .step (w:=[true,false,true,true,false,false,true,false,true,true,false,false,true,false,true,true,false,false,true,false]) (j:=0) (.child [true] 0 (.snoc .nil .nil) 12 (w:=[false,true,true,false,false,true,false,true,true,false,false,true,false,true,true,false,false,true,false]) (copyClose (v:=[false,true,true,false,false,true]) (a:=[false,true,true,false,false,true,false,true,true,false,false,true]) (b:=[true,true,false,false,true]) rfl (by decide))) path29
theorem path27 : Path [true,false,true,true,false,true,false] 11 26 :=
  .step (w:=[true,false,true,true,false,true]) (j:=12) (.close [true,false,true,true,false,true] 11) path28
theorem path26 : Path [true,false,true,true,false,true,false,false] 10 26 :=
  .step (w:=[true,false,true,true,false,true,false]) (j:=11) (.close [true,false,true,true,false,true,false] 10) path27
theorem path25 : Path [true,false,true,true,false,true,false,false,true] 9 26 :=
  .step (w:=[true,false,true,true,false,true,false,false]) (j:=10) (.root (.snoc (.snoc .nil .nil) (.snoc (.snoc .nil .nil) .nil)) 9) path26
theorem path24 : Path [true,false,true,true,false,true,false,false,true,false] 8 26 :=
  .step (w:=[true,false,true,true,false,true,false,false,true]) (j:=9) (.close [true,false,true,true,false,true,false,false,true] 8) path25
theorem path23 : Path [true,false,true,true,false,true,false,false,true,false,true] 7 26 :=
  .step (w:=[true,false,true,true,false,true,false,false,true,false]) (j:=8) (.root (.snoc (.snoc (.snoc .nil .nil) (.snoc (.snoc .nil .nil) .nil)) .nil) 7) path24
theorem path22 : Path [true,false,true,true,false,true,false,false,true,false,true,false] 6 26 :=
  .step (w:=[true,false,true,true,false,true,false,false,true,false,true]) (j:=7) (.close [true,false,true,true,false,true,false,false,true,false,true] 6) path23
theorem path21 : Path [true,false,true,true,false,true,false,false,true,false,true,false,true] 5 26 :=
  .step (w:=[true,false,true,true,false,true,false,false,true,false,true,false]) (j:=6) (.root (.snoc (.snoc (.snoc (.snoc .nil .nil) (.snoc (.snoc .nil .nil) .nil)) .nil) .nil) 5) path22
theorem path20 : Path [true,false,true,true,false,true,false,false,true,false,true,false,true,false] 4 26 :=
  .step (w:=[true,false,true,true,false,true,false,false,true,false,true,false,true]) (j:=5) (.close [true,false,true,true,false,true,false,false,true,false,true,false,true] 4) path21
theorem path19 : Path [true,false,true,true,false,true,false,false,true,false,true,false,true,false,true] 3 26 :=
  .step (w:=[true,false,true,true,false,true,false,false,true,false,true,false,true,false]) (j:=4) (.root (.snoc (.snoc (.snoc (.snoc (.snoc .nil .nil) (.snoc (.snoc .nil .nil) .nil)) .nil) .nil) .nil) 3) path20
theorem path18 : Path [true,false,true,true,false,true,false,false,true,false,true,false,true,false,true,false] 2 26 :=
  .step (w:=[true,false,true,true,false,true,false,false,true,false,true,false,true,false,true]) (j:=3) (.close [true,false,true,true,false,true,false,false,true,false,true,false,true,false,true] 2) path19
theorem path17 : Path [true,false,true,true,false,true,false,false,true,false,true,false,true,false,true,false,true] 1 26 :=
  .step (w:=[true,false,true,true,false,true,false,false,true,false,true,false,true,false,true,false]) (j:=2) (.root (.snoc (.snoc (.snoc (.snoc (.snoc (.snoc .nil .nil) (.snoc (.snoc .nil .nil) .nil)) .nil) .nil) .nil) .nil) 1) path18
theorem path16 : Path [true,false,true,true,false,true,false,false,true,false,true,false,true,false,true,false,true,false] 0 26 :=
  .step (w:=[true,false,true,true,false,true,false,false,true,false,true,false,true,false,true,false,true]) (j:=1) (.close [true,false,true,true,false,true,false,false,true,false,true,false,true,false,true,false,true] 0) path17
theorem path15 : Path [true,false,true,true,false,true,false,false,true,false,true,true] 5 26 :=
  .step (w:=[true,false,true,true,false,true,false,false,true,false,true,false,true,false,true,false,true,false]) (j:=0) (.child [true,false,true,true,false,true,false,false,true] 0 .nil 5 (w:=[false,true,false,true,false,true,false,true,false]) (copyOpen (v:=[false,true,false,true]) (a:=[false,true,false,true,false]) (b:=[false,true,false]) rfl (by decide))) path16
theorem path14 : Path [true,false,true,true,false,true,false,false,true,false,true,true,false] 4 26 :=
  .step (w:=[true,false,true,true,false,true,false,false,true,false,true,true]) (j:=5) (.close [true,false,true,true,false,true,false,false,true,false,true,true] 4) path15
theorem path13 : Path [true,false,true,true,false,true,false,false,true,false,true,true,false,false] 3 26 :=
  .step (w:=[true,false,true,true,false,true,false,false,true,false,true,true,false]) (j:=4) (.close [true,false,true,true,false,true,false,false,true,false,true,true,false] 3) path14
theorem path12 : Path [true,false,true,true,false,true,false,false,true,false,true,true,false,false,true] 2 26 :=
  .step (w:=[true,false,true,true,false,true,false,false,true,false,true,true,false,false]) (j:=3) (.root (.snoc (.snoc (.snoc (.snoc .nil .nil) (.snoc (.snoc .nil .nil) .nil)) .nil) (.snoc .nil .nil)) 2) path13
theorem path11 : Path [true,false,true,true,false,true,false,false,true,false,true,true,false,false,true,false] 1 26 :=
  .step (w:=[true,false,true,true,false,true,false,false,true,false,true,true,false,false,true]) (j:=2) (.close [true,false,true,true,false,true,false,false,true,false,true,true,false,false,true] 1) path12
theorem path10 : Path [true,false,true,true,false,true,false,false,true,false,true,true,false,false,true,false,true] 0 26 :=
  .step (w:=[true,false,true,true,false,true,false,false,true,false,true,true,false,false,true,false]) (j:=1) (.root (.snoc (.snoc (.snoc (.snoc (.snoc .nil .nil) (.snoc (.snoc .nil .nil) .nil)) .nil) (.snoc .nil .nil)) .nil) 0) path11
theorem path9 : Path [true,false,true,true,false,true,false,false,true,false,true,true,false,true] 2 26 :=
  .step (w:=[true,false,true,true,false,true,false,false,true,false,true,true,false,false,true,false,true]) (j:=0) (.child [true,false,true,true,false,true,false,false,true] 0 (.snoc .nil .nil) 2 (w:=[false,true,true,false,false,true,false,true]) (copyOpen (v:=[false,true,true,false,false,true]) (a:=[false,true]) (b:=[false,false,true,false,true]) rfl (by decide))) path10
theorem path8 : Path [true,false,true,true,false,true,false,false,true,false,true,true,false,true,false] 1 26 :=
  .step (w:=[true,false,true,true,false,true,false,false,true,false,true,true,false,true]) (j:=2) (.close [true,false,true,true,false,true,false,false,true,false,true,true,false,true] 1) path9
theorem path7 : Path [true,false,true,true,false,true,false,false,true,false,true,true,false,true,false,false] 0 26 :=
  .step (w:=[true,false,true,true,false,true,false,false,true,false,true,true,false,true,false]) (j:=1) (.close [true,false,true,true,false,true,false,false,true,false,true,true,false,true,false] 0) path8
theorem path6 : Path [true,false,true,true,false,true,false,true] 6 26 :=
  .step (w:=[true,false,true,true,false,true,false,false,true,false,true,true,false,true,false,false]) (j:=0) (.child [true] 0 (.snoc (.snoc .nil .nil) .nil) 6 (w:=[false,true,true,false,true,false,false,true,false,true,true,false,true,false,false]) (copyClose (v:=[false,true,true,false,true,false,false,true]) (a:=[false,true,true,false,true,false]) (b:=[true,false,true,true,false,true,false]) rfl (by decide))) path7
theorem path5 : Path [true,false,true,true,false,true,false,true,false] 5 26 :=
  .step (w:=[true,false,true,true,false,true,false,true]) (j:=6) (.close [true,false,true,true,false,true,false,true] 5) path6
theorem path4 : Path [true,false,true,true,false,true,false,true,false,false] 4 26 :=
  .step (w:=[true,false,true,true,false,true,false,true,false]) (j:=5) (.close [true,false,true,true,false,true,false,true,false] 4) path5
theorem path3 : Path [true,false,true,true,false,true,false,true,false,false,true] 3 26 :=
  .step (w:=[true,false,true,true,false,true,false,true,false,false]) (j:=4) (.root (.snoc (.snoc .nil .nil) (.snoc (.snoc (.snoc .nil .nil) .nil) .nil)) 3) path4
theorem path2 : Path [true,false,true,true,false,true,false,true,false,false,true,false] 2 26 :=
  .step (w:=[true,false,true,true,false,true,false,true,false,false,true]) (j:=3) (.close [true,false,true,true,false,true,false,true,false,false,true] 2) path3
theorem path1 : Path [true,false,true,true,false,true,false,true,false,false,true,false,true] 1 26 :=
  .step (w:=[true,false,true,true,false,true,false,true,false,false,true,false]) (j:=2) (.root (.snoc (.snoc (.snoc .nil .nil) (.snoc (.snoc (.snoc .nil .nil) .nil) .nil)) .nil) 1) path2
theorem path0 : Path [true,false,true,true,false,true,false,true,false,false,true,false,true,false] 0 26 :=
  .step (w:=[true,false,true,true,false,true,false,true,false,false,true,false,true]) (j:=1) (.close [true,false,true,true,false,true,false,true,false,false,true,false,true] 0) path1

theorem firstPath : Path warmWord 0 26 := path0
theorem first : Pairs.Run machine cfg604 port := by
  have nz : Back.Bright (dye 6) := by constructor <;> decide
  exact Back.runPath warmCore nz (l:=[2]) (i:=25) (by decide) firstPath ⟨_,rfl⟩
theorem reload : Reaches machine port enter 84 := by rfl
theorem second : Pairs.Run machine initConfig enter :=
  (Pairs.Run.trans (show Pairs.Run machine _ _ from ⟨_,to604⟩) first).trans ⟨84,reload⟩

end BB.Cut.P57B
