import TorusFiveBinaryTest

/-! Soundness of the odd-cycle witnesses. -/
namespace Torus.BinaryCases.Geo
variable {p n : ℕ} {R : Root p} {L : Chord p} {a b d : ZMod p}

theorem collision_false (v : AtMostOne R) (h : collision R n) : False := by
  obtain ⟨ne,hx,hy⟩ := of_decide_eq_true h
  exact ne (v _ _ hx hy)

theorem tri_false (v : Paint R L) (h : tri R L n) : False := by
  obtain ⟨g,e⟩ := v
  obtain ⟨xy,yz,zx,x,y,z,f,h,i⟩ := of_decide_eq_true h
  exact (show ∀ x y z : Bit, x ≠ y → y ≠ z → z ≠ x → False by decide) _ _ _
    (e _ _ _ xy x y f) (e _ _ _ yz y z h) (e _ _ _ zx z x i)

theorem pent_false (v : Paint R L) (h : pent R L n) : False := by
  obtain ⟨g,e⟩ := v
  obtain ⟨xy,yz,zw,wu,ux,x,y,z,w,u,f,h,i,j,k⟩ := of_decide_eq_true h
  have same := (show ∀ x y z : Bit, x ≠ y → y ≠ z → x = z by decide)
  have xz := same _ _ _ (e _ _ _ xy x y f) (e _ _ _ yz y z h)
  have zu := same _ _ _ (e _ _ _ zw z w i) (e _ _ _ wu w u j)
  exact e _ _ _ ux u x k (xz.trans zu).symm

theorem rejectP (v : Verified (verifyP (p:=p))) (nz : a ≠ 0)
    (one : AtMostOne (rp a b d)) (f : Paint (rp a b d) (front a b d))
    (g : Paint (rp a b d) (back a b d)) : False := by
  obtain ⟨n,h⟩ := v a b d
  unfold verifyP at h
  split at h
  · exact nz (of_decide_eq_true h)
  · exact collision_false one h
  · exact tri_false f h
  · exact tri_false g h
  · exact pent_false f h
  exact pent_false g h

theorem rejectH (v : Verified (verifyH (p:=p))) (nz : d ≠ 0)
    (one : AtMostOne (rh a b d)) (f : Paint (rh a b d) (side a b d)) : False := by
  obtain ⟨n,h⟩ := v a b d
  unfold verifyH at h
  split at h
  · exact nz (of_decide_eq_true h)
  · exact collision_false one h
  exact tri_false f h

def sweep (test : Test p) (keys : List (List ℕ)) :=
  (List.range p).all fun a => (List.range p).all fun b =>
    rowOK test a b ((keys[a]?.getD [])[b]?.getD 0)

theorem verified [NeZero p] {test : Test p} {keys : List (List ℕ)} (h : sweep test keys) :
    Verified test := by
  intro a b d
  have ha := List.all_eq_true.mp h a.val (List.mem_range.mpr a.val_lt)
  have hb := List.all_eq_true.mp ha b.val (List.mem_range.mpr b.val_lt)
  have hd := List.all_eq_true.mp hb d.val (List.mem_range.mpr d.val_lt)
  simp only [ZMod.natCast_zmod_val] at hd
  exact ⟨_,hd⟩

#print axioms rejectP
#print axioms rejectH
#print axioms verified
end Torus.BinaryCases.Geo
