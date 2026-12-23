import TorusFiveTwentyFourRays
namespace Torus.TwentyFour
variable {B : Board} {r r' : K} {s : Par}

abbrev unused (d a : H) := ∀ t : H, low t=1 → d ≠ t*(2*a)

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
theorem cover : ∀ a b c : H, unused 2 a → unused 4 b → unused 6 c → 4*b=0 →
    (∀ t : H, (a=2*t → b≠4*t) ∧ (a=2*t → c≠6*t) ∧ (b=4*t → c≠6*t)) →
    ∀ t : H, a=2*t ∨ b=4*t ∨ c=6*t := by
  unfold unused
  decide +kernel

abbrev Board.W (T : Board) (i : I) : H := ↑((T.f i).2/4)
def Board.matchW (T : Board) (t : H) (i j : I) : Prop :=
  T.par j=T.par i ∧ low (T.Y j)=low (T.Y i) ∧ T.W j-T.W i=(T.X j-T.X i)*t

theorem Board.lineW {i j k : I} {t : H} (hj : B.matchW t i j) (hk : B.matchW t i k) :
    Line 8 32 (B.f i) (B.f j) (B.f k) := by
  obtain ⟨a,ha⟩ := ZMod.intCast_surjective t
  have move (v) (hv : B.matchW t i v) :
      (B.f v).2-(B.f i).2 ≡ ((B.f v).1-(B.f i).1)*(4*a) [ZMOD (32:ℕ)] := by
    have d1 := (ZMod.intCast_eq_intCast_iff _ _ 2).mp hv.1
    have e := hv.2.1
    simp only [Board.Y,map_intCast] at e
    have d2 := (ZMod.intCast_eq_intCast_iff _ _ 2).mp e
    have eq : (B.f v).2-(B.f i).2 = 4*((B.f v).2/4-(B.f i).2/4) := by
      unfold Int.ModEq at d1 d2
      norm_num at d1 d2
      omega
    have mv : (B.f v).2/4-(B.f i).2/4 ≡ ((B.f v).1-(B.f i).1)*a [ZMOD (8:ℕ)] := by
      rw [← ZMod.intCast_eq_intCast_iff,Int.cast_sub,Int.cast_mul,Int.cast_sub,ha]
      exact hv.2.2
    rw [eq,mul_left_comm]
    exact mv.mul_left' (c:=4)
  exact ⟨(B.f j).1-(B.f i).1,(B.f k).1-(B.f i).1,1,4*a,
    by simp,move j hj,by simp,move k hk⟩

theorem Graph.unused (A : Graph B r s) (x d : H) (hd : low d=0) (nz : d ≠ 0) :
    unused d (A.W (x+d)-A.W x) := by
  have e : low x = low (x+d) := by rw [map_add,hd,add_zero]
  have h := A.same e
  simp only [Graph.Y,Board.Y,map_intCast] at h
  have md := (ZMod.intCast_eq_intCast_iff _ _ 2).mp h
  have eq : (B.f (A.idx (x+d))).2/2-(B.f (A.idx x)).2/2 =
      2*((B.f (A.idx (x+d))).2/4-(B.f (A.idx x)).2/4) := by
    unfold Int.ModEq at md
    norm_num at md
    omega
  have move : A.Y (x+d)-A.Y x=2*(A.W (x+d)-A.W x) := by
    have v := congrArg (fun z : ℤ => (z:H)) eq
    simp only [Int.cast_sub,Int.cast_mul,Int.cast_ofNat] at v
    exact v
  intro t ht bad
  rw [← move] at bad
  have w := A.unique ht e (by unfold Graph.ray;linear_combination bad)
  exact nz (add_left_cancel ((show x+d=x+0 by rw [add_zero];exact w.symm)))

theorem Graph.mW (A : Graph B r s) (x : H) {d t : H}
    (hd : low d=0) (e : A.W (x+d)-A.W x=d*t) : B.matchW t (A.idx x) (A.idx (x+d)) := by
  refine ⟨(A.par _).trans (A.par _).symm,A.same (by rw [map_add,hd,add_zero]),?_⟩
  rw [A.hor,A.hor,add_sub_cancel_left]
  exact e

theorem Graph.covered (A : Graph B r s) (x t : H) :
    ∃ u : H, x ≠ u ∧ low x=low u ∧ B.matchW t (A.idx x) (A.idx u) := by
  have avoid {d e : H} (hd : low d=0) (he : low e=0)
      (nd : 0 ≠ d) (ne : 0 ≠ e) (de : d ≠ e) (w : H)
      (a : A.W (x+d)-A.W x=d*w) (b : A.W (x+e)-A.W x=e*w) : False := by
    have different {u : H} (no : 0 ≠ u) : x ≠ x+u :=
      fun h => no (add_left_cancel ((add_zero x).trans h))
    exact B.avoid (A.inj.ne (different nd)) (A.inj.ne (different ne))
      (A.inj.ne (fun h => de (add_left_cancel h)))
      (Board.lineW (A.mW x hd a) (A.mW x he b))
      (B.vertical3 ((A.row _).trans (A.row _).symm) ((A.row _).trans (A.row _).symm))
  have take (d : H) (hd : low d=0) (nd : 0 ≠ d) (a : A.W (x+d)-A.W x=d*t) :
      ∃ u : H, x ≠ u ∧ low x=low u ∧ B.matchW t (A.idx x) (A.idx u) :=
    ⟨x+d,fun h => nd (add_left_cancel ((add_zero x).trans h)),
      by rw [map_add,hd,add_zero],A.mW x hd a⟩
  have h := cover _ _ _ (A.unused x 2 (by decide) (by decide))
    (A.unused x 4 (by decide) (by decide)) (A.unused x 6 (by decide) (by decide))
    (by rw [mul_sub,A.shared,sub_self])
    (fun w => ⟨avoid (d:=2) (e:=4) (by decide) (by decide) (by decide) (by decide) (by decide) w,
      avoid (d:=2) (e:=6) (by decide) (by decide) (by decide) (by decide) (by decide) w,
      avoid (d:=4) (e:=6) (by decide) (by decide) (by decide) (by decide) (by decide) w⟩) t
  rcases h with f|f|f
  · exact take 2 (by decide) (by decide) f
  · exact take 4 (by decide) (by decide) f
  exact take 6 (by decide) (by decide) f

theorem Graph.other_tag (A : Graph B r s) (E : Graph B r' s) (ne : A.tag ≠ E.tag) (x : H) :
    ∃ y t : H, B.matchW t (A.idx x) (E.idx y) := by
  refine ⟨x+1,E.W (x+1)-A.W x,(E.par _).trans (A.par _).symm,?_,?_⟩
  · change low (E.Y (x+1))=low (A.Y x)
    rw [A.parity,E.parity,map_add,map_one]
    exact (by decide : ∀ a b u : Par, a ≠ b → u+1+b=u+a) _ _ _ ne
  rw [A.hor,E.hor,add_sub_cancel_left,one_mul]
  rfl

#print axioms Graph.covered
end Torus.TwentyFour
