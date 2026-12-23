import TorusFiveJointBinary
namespace Torus.PairCode
open Digits Interleave
variable {q a k b d h n p r t u j l : ℕ}
variable {A B C : ℕ × ℕ}
variable {s w c m:ℕ} {X Y Z:ℤ}

structure Link (q a p k r s w:ℕ) (A B C:ℕ×ℕ) : Prop extends Board q a A B C where
  hr : r<p
  hs : s<p
  hw : w<p
  left : (s:ℤ)-r=q^k*((B.2:ℤ)-A.2)
  right : (w:ℤ)-r=q^k*((C.2:ℤ)-A.2)


theorem Link.rotate (H:Link q a p k r s w A B C) : Link q a p k s w r B C A :=
  ⟨H.toBoard.rotate,H.hs,H.hw,H.hr,by linear_combination H.right-H.left,
    by linear_combination -H.left⟩

theorem Link.eq (H:Link q a p k r s w A B C) (hq:0<q) (e:r=s) : A.2=B.2 := by
  have v := H.left
  rw [e,sub_self] at v
  exact_mod_cast (sub_eq_zero.mp
    ((mul_eq_zero.mp v.symm).resolve_left (show (q:ℤ)^k≠0 by positivity))).symm

theorem Link.next (H:Link q a p k r s w A B C) (hq:0<q)
    (v:common q 1 A B) (u:common q 1 A C) :
    Link q (a-1) p (k+1) r s w (tail q A) (tail q B) (tail q C) := by
  refine ⟨H.toBoard.down hq v u,H.hr,H.hs,H.hw,?_,?_⟩
  · rw [H.left,diff_digit v.low.2.symm,pow_succ,mul_assoc]
    rfl
  rw [H.right,diff_digit u.low.2.symm,pow_succ,mul_assoc]
  rfl

theorem Link.endAt (H:Link q a p k r s w A B C) (hq:q.Prime) (odd:2<q) (size:p≤q^k) :
    False := by
  have e := (mod_nat.mp (show (q:ℤ)^k∣(s:ℤ)-r from ⟨_,H.left⟩)).eq_of_lt_of_lt
    (H.hr.trans_le size) (H.hs.trans_le size)
  have f := (mod_nat.mp (show (q:ℤ)^k∣(w:ℤ)-r from ⟨_,H.right⟩)).eq_of_lt_of_lt
    (H.hr.trans_le size) (H.hw.trans_le size)
  exact H.toBoard.vanish hq odd (H.eq hq.pos e) (H.rotate.rotate.eq hq.pos f.symm).symm

theorem Link.x_rule (H:Link q a p k r s w A B C) (hq:q.Prime) (odd:2<q) (e:r=s) :
    C.1%q=A.1%q ∨ C.1%q=B.1%q := by
  by_cases u:A.1%q=B.1%q
  · have g := H.eq hq.pos e
    have d : common q 1 A B := ⟨one_dvd u,one_dvd (by rw [g])⟩
    exact .inl (H.grid.force (b:=0) hq odd H.x H.y H.ab d (.inl g)).low.1.symm
  by_contra! no
  exact H.grid.parabola hq H.x H.y u no.1.symm no.2.symm

theorem Link.y_rule (H:Link q a p k r s w A B C) (hq:q.Prime) (odd:2<q)
    (u:A.1%q=B.1%q) (e:r=s) : C.2%q=A.2%q ∨ C.2%q=B.2%q := by
  have g := H.eq hq.pos e
  have d : common q 1 A B := ⟨one_dvd u,one_dvd (by rw [g])⟩
  exact .inl (H.grid.force (b:=0) hq odd H.x H.y H.ab d (.inl g)).low.2.symm

#print axioms Link.next
#print axioms Link.endAt
end Torus.PairCode
