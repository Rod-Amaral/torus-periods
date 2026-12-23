import TorusFiveTritColor
import TorusFiveTritDecode
namespace Torus.Interleave
open Digits
variable {a p k t j x y z r s n e g v w : ℕ} {u b c:ℤ}

def badgeAt (r x:ℕ) := badge r (x/2%2)

theorem trit_impossible (ha:0<a) (hx:x<2^a) (hy:y<2^a) (hz:z<2^a)
    (hr:r<3) (hs:s<3) (hw:w<3) (he:e<2) (hg:g<2) (hv:v<2)
    (H:Flat ((2:ℤ)^a) ((2:ℤ)^(2*a-1)) (mark a 2 e x r) (mark a 2 g y s) (mark a 2 v z w))
    (U:lockstep 3 (pack e x) (pack g y) (pack v z) r s)
    (V:lockstep 3 (pack g y) (pack v z) (pack e x) s w)
    (W:lockstep 3 (pack v z) (pack e x) (pack g y) w r)
    (L:jointly 3 2 (pack e x) (pack g y) (pack v z) r s w (badgeAt r x) (badgeAt s y) (badgeAt w z)) :
    False := by
  obtain ⟨eq,eq',l⟩:=decode (by decide) hr hs hw U V W L
  have P:=unpack U eq eq'
  have Q:=unpack V (eq.symm.trans eq') eq.symm
  have R:=unpack W eq'.symm (eq'.symm.trans eq)
  simp only [starts he,starts hg,starts hv] at eq eq'
  subst g v
  have sub (x:ℕ) : pack e x/2=x := by unfold pack;omega
  simp only [sub] at P Q R l
  obtain ⟨lo,far,tail⟩:=decode (by decide) hr hs hw P Q R l
  have d:=final_test tail
  norm_num at d
  exact triple_code ⟨r,hr⟩ ⟨s,hs⟩ ⟨w,hw⟩ ⟨x/2%2,by omega⟩ ⟨y/2%2,by omega⟩ ⟨z/2%2,by omega⟩
    (separate ha hx hy lo far H P)
    (separate ha hy hz (lo.symm.trans far) lo.symm H.rotate Q)
    (separate ha hz hx far.symm (far.symm.trans lo) H.rotate.rotate R) d

def ternary (i:Group a 3) : Point := coded 3 2 (letter i) i.2.2.val (badgeAt i.2.2.val i.2.1.val)

theorem trit_clear {i j l:Group a 3} (ha:0<a) (ij:i≠j) (il:i≠l) (jl:j≠l)
    (B:Line (2^a) (2^(2*a-1)) (binary 2 i) (binary 2 j) (binary 2 l))
    (P:Line 3 27 (ternary i) (ternary j) (ternary l)) : False := by
  obtain ⟨d,e,m,n,x,y,z,w⟩ := B
  simp only [Int.natCast_pow,Nat.cast_ofNat] at x y z w
  have H : Flat ((2:ℤ)^a) ((2:ℤ)^(2*a-1)) (binary 2 i) (binary 2 j) (binary 2 l) :=
    ⟨d*m,d*n,e*m,e*n,x.symm,y.symm,z.symm,w.symm,by ring⟩
  have size:3≤2^2:=by decide
  apply trit_impossible ha i.2.1.isLt j.2.1.isLt l.2.1.isLt i.2.2.isLt j.2.2.isLt l.2.2.isLt
    i.1.isLt j.1.isLt l.1.isLt H (guard ha size ij il jl H) (guard ha size jl ij.symm il.symm H.rotate)
    (guard ha size il.symm jl.symm ij H.rotate.rotate)
  obtain ⟨d,e,m,n,x,y,z,w⟩ := P
  exact ⟨d*m,d*n,e*m,e*n,x.symm,y.symm,z.symm,w.symm,by ring⟩

#print axioms trit_impossible
#print axioms trit_clear
end Torus.Interleave
