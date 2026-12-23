import TorusFiveJointMarks
namespace Torus.PairCode
open Digits Interleave
variable {q a k b d h n p r t u j l : ℕ}
variable {A B C : ℕ × ℕ}
variable {s w c m:ℕ} {X Y Z:ℤ}
variable {i v f:Tag q a p}

theorem peel_flag (hq:0<q) (ha:0<a) (H:flagged i v f) (e:i.1=v.1) (g:i.1=f.1) :
    Sheet q a (loc i) (loc v) (loc f) := by
  unfold flagged at H
  rw [show 3*a-1=3*a-2+1 by omega,pow_succ'] at H
  conv at H => arg 1;rw [←one_mul ((q:ℤ)^a)]
  apply shrink one_ne_zero (show (q:ℤ)≠0 by positivity) H
  all_goals simp only [flag,component,chart,←e,←g,one_mul,add_sub_add_left_eq_sub,mul_sub]

theorem obstruction (hq:q.Prime) (odd:2<q) (ha:0<a)
    (cop:Nat.Coprime q p) (size:q≤2^t) (large:p≤q^(width 4 n))
    (iv:i≠v) (if':i≠f) (vf:v≠f) (H:flagged i v f) (O:other t n i v f) : False := by
  obtain ⟨e,g⟩ := same_three (x:=i.1.val) (y:=v.1.val) (z:=f.1.val)
    (fun h => congrArg Fin.val (both_flags hq ha iv H O (Fin.ext h)))
    (fun h => congrArg Fin.val (both_flags (t:=t) (n:=n) hq ha vf H.rotate O.rotate (Fin.ext h)))
    (fun h => congrArg Fin.val (both_flags (t:=t) (n:=n) hq ha if'.symm H.rotate.rotate
      O.rotate.rotate (Fin.ext h))) (by omega)
  have S := peel_flag hq.pos ha H (Fin.ext e) (Fin.ext g)
  have K : Board q a (loc i) (loc v) (loc f) :=
    ⟨S,i.2.1.isLt,v.2.1.isLt,f.2.1.isLt,loc_ne iv (Fin.ext e),loc_ne if' (Fin.ext g),
      loc_ne vf (Fin.ext (e.symm.trans g))⟩
  have P : Link q a p 0 (loc i).2 (loc v).2 (loc f).2 (loc i) (loc v) (loc f) :=
    ⟨K,i.2.2.isLt,v.2.2.isLt,f.2.2.isLt,by simp,by simp⟩
  have hp := Nat.zero_le _ |>.trans_lt i.2.2.isLt
  have L := strip_digit hp O (by rw [e]) (by rw [g])
  exact P.exhaust (d:=4) hq odd cop size large L

theorem clear (hq:q.Prime) (odd:2<q) (ha:0<a)
    (cop:Nat.Coprime q p) (size:q≤2^t) (large:p≤q^(width 4 n))
    (iv:i≠v) (if':i≠f) (vf:v≠f)
    (H:Line (q^a) (q^(3*a-1)) (flag i) (flag v) (flag f))
    (O:Line p (p^(2*t*4+n+1)) (track t n i) (track t n v) (track t n f)) : False := by
  apply obstruction hq odd ha cop size large iv if' vf
  · obtain ⟨d,e,l,m,x,y,z,w⟩ := H
    simp only [Int.natCast_pow] at x y z w
    exact ⟨d*l,d*m,e*l,e*m,x.symm,y.symm,z.symm,w.symm,by ring⟩
  obtain ⟨d,e,l,m,x,y,z,w⟩ := O
  simp only [Int.natCast_pow] at y w
  exact ⟨d*l,d*m,e*l,e*m,x.symm,y.symm,z.symm,w.symm,by ring⟩

#print axioms clear
end Torus.PairCode
