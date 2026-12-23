import TorusFiveGlobalNext
namespace Torus.PairCode
open Digits Interleave
variable {q a k b d h n p r t u j l : ℕ}
variable {A B C : ℕ × ℕ}
variable {s w c m:ℕ} {X Y Z:ℤ}

variable {i v f:Tag q a p}

def delivery (t n k:ℕ) (i:Tag q a p) : Point :=
  component p (loc i).2 i.1.val (carryBits p 0 (fake t i) (nextLayer q p n (loc i)) k)

abbrev through (t n k:ℕ) (i v f:Tag q a p) :=
  Flat (↑p) ((p:ℤ)^(n+1+k+1)) (delivery t n k i) (delivery t n k v) (delivery t n k f)

theorem encoded (hq:q.Prime) (odd:2<q) (cop:Nat.Coprime q p) (cop₂:Nat.Coprime 2 p)
    (bound:2^(extent 0 k/2+1)≤q^l) (range:q^16≤2^(extent 0 k/2))
    (big:p≤2^t) (large:p≤q^(width 4 n))
    (iv:i≠v) (if':i≠f) (vf:v≠f)
    (H:shownAt l (extent 0 k/2) i v f) (O:through t n k i v f) : False := by
  obtain ⟨e,g⟩ := same_three (x:=i.1.val) (y:=v.1.val) (z:=f.1.val)
    (fun h => congrArg Fin.val (same_tags hq bound iv H O (Fin.ext h)))
    (fun h => congrArg Fin.val (same_tags hq bound vf H.rotate O.rotate (Fin.ext h)))
    (fun h => congrArg Fin.val (same_tags hq bound if'.symm H.rotate.rotate
      O.rotate.rotate (Fin.ext h))) (by omega)
  have ok := fake_ok (t:=t) hq bound iv if' vf H (Fin.ext e) (Fin.ext g)
  have hp := Nat.zero_le _ |>.trans_lt i.2.2.isLt
  have L := strip_digit hp O (by rw [e]) (by rw [g])
  obtain ⟨eq,R⟩ := bits (x:=toy i) (y:=toy v) (z:=toy f) (m:=n+1) (h:=0) (n:=k) cop₂ big rfl rfl (by simp [Agree]) ok L
  obtain ⟨di,ei⟩ := decode_fake big (Fin.ext e : i.1=v.1) eq.1
  obtain ⟨df,ef⟩ := decode_fake big (Fin.ext g : i.1=f.1) eq.2
  have S := reveal hq.pos H ei ef
  have K : Board q a (loc i) (loc v) (loc f) :=
    ⟨S,i.2.1.isLt,v.2.1.isLt,f.2.1.isLt,loc_ne iv (Fin.ext e),loc_ne if' (Fin.ext g),
      loc_ne vf (Fin.ext (e.symm.trans g))⟩
  have P : Link q a p 0 (loc i).2 (loc v).2 (loc f).2 (loc i) (loc v) (loc f) :=
    ⟨K,i.2.2.isLt,v.2.2.isLt,f.2.2.isLt,by simp,by simp⟩
  exact read_next hq odd cop cop₂ P range di df large R

#print axioms encoded
end Torus.PairCode
