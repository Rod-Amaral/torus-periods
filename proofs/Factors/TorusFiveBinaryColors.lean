import TorusFiveBinaryRays

namespace Torus.BinaryThree
variable {n : ℕ} (B : Board n)

theorem low_line {u v w : Point} (hn : 0 < n)
    (l : Line (M n) (N n) u v w)
    (x : ¬ (2:ℤ) ∣ w.1-u.1) (y : (4:ℤ) ∣ w.2-u.2) : (4:ℤ) ∣ v.2-u.2 := by
  obtain ⟨i,j,a,b,_,iv,jx,jy⟩ := l
  have two : (2:ℤ) ∣ (M n:ℤ) := by
    rw [M,Nat.cast_pow,Nat.cast_ofNat];exact dvd_pow_self _ (by omega)
  have four : (4:ℤ) ∣ (N n:ℤ) := by
    rw [N,Nat.cast_pow,Nat.cast_ofNat];exact pow_dvd_pow (2:ℤ) (show 2 ≤ n+1+n by omega)
  have odd : ¬ (2:ℤ) ∣ j := fun e => x ((jx.of_dvd two).dvd_iff.mpr (dvd_mul_of_dvd_left e _))
  have p := Nat.prime_iff_prime_int.mp Nat.prime_two
  have eq := (jy.of_dvd four).dvd_iff.mp y
  have hb : (2:ℤ) ∣ b := (p.dvd_or_dvd ((by decide : (2:ℤ) ∣ 4).trans eq)).resolve_left odd
  obtain ⟨t,rfl⟩ := hb
  have ht : (2:ℤ) ∣ j*t := by
    rw [mul_left_comm] at eq
    omega
  have div : (4:ℤ) ∣ 2*t := by
    have := (p.dvd_or_dvd ht).resolve_left odd
    omega
  exact (iv.of_dvd four).dvd_iff.mpr (dvd_mul_of_dvd_right div _)

theorem Board.same_bit {r r' : K} {s d z : Par} {q : K} (hn : 0 < n)
    (hr : B.active r s d) (he : B.active r' s z) (ne : r ≠ r')
    (diff : d≠z) (mono : ∀ i, B.par i=s → B.z i=q) (b : Par) :
    ∃ i j, B.r i=r ∧ B.r j=r ∧ B.par i=s ∧ B.par j=s ∧
      B.x i=b ∧ B.x j=b ∧ B.high i ≠ B.high j := by
  have choose (k : K) (bit : Par) :
      ∃ g : Shear.Ix 2 (n+1) → I n, Function.Injective g ∧ (∀ j, B.r (g j)=k) ∧
        Shear.First (a:=n) (fun j => B.f (g j)) ∧ ∃ i, B.par (g i)=s ∧ B.x (g i)=bit := by
    obtain ⟨g,inj,rr,c⟩ := B.slice k
    obtain ⟨t,rfl⟩ := ZMod.intCast_surjective bit
    obtain ⟨i,hi,dx⟩ := Shear.prescribed c s t
    have dv : (2:ℤ) ∣ (B.f (g i)).1-t := (dvd_pow_self _ (Nat.succ_ne_zero n)).trans dx
    exact ⟨g,inj,rr,c,i,hi,((ZMod.intCast_eq_intCast_iff t _ 2).mpr
      (Int.modEq_iff_dvd.mpr dv)).symm⟩
  obtain ⟨g,inj,rr,c,i,pi,xi⟩ := choose r b
  obtain ⟨f,_,ee,_,k,pk,xk⟩ := choose r' (b+1)
  have dx : ¬ (2:ℤ) ∣ (B.f (f k)).1-(B.f (g i)).1 := by
    intro w
    have e : B.x (g i)=B.x (f k) := (ZMod.intCast_eq_intCast_iff ..).mpr (Int.modEq_iff_dvd.mpr w)
    rw [xi,xk] at e
    exact (by decide : ∀ a : Par, a≠a+1) b e
  have ey : B.y (g i)=B.y (f k) := by
    have a := hr _ (rr i) pi
    have v := he _ (ee k) pk
    rw [Board.tag,xi] at a
    rw [Board.tag,xk] at v
    exact (by decide : ∀ u v b d z : Par, u-b=d → v-(b+1)=z → d≠z → u=v) _ _ _ _ _ a v diff
  have eh := (ZMod.intCast_eq_intCast_iff ..).mp (pi.trans pk.symm)
  have el := (ZMod.intCast_eq_intCast_iff ..).mp ey
  unfold Int.ModEq at eh el
  norm_num at eh el
  have dy : (4:ℤ) ∣ (B.f (f k)).2-(B.f (g i)).2 := by omega
  obtain ⟨j,ij,pj,line⟩ := Shear.across c i (B.f (f k)) dx ((by decide : (2:ℤ) ∣ 4).trans dy)
  have ps : B.par (g j)=s := ((ZMod.intCast_eq_intCast_iff _ _ 2).mpr
    (Int.modEq_iff_dvd.mpr pj)).symm.trans pi
  have low := low_line hn line dx dy
  have ye : B.y (g j)=B.y (g i) := by
    rw [Board.y,Board.y,ZMod.intCast_eq_intCast_iff]
    change ((B.f (g j)).2/2)%2=((B.f (g i)).2/2)%2
    change (4:ℤ) ∣ (B.f (g j)).2-(B.f (g i)).2 at low
    omega
  have ex := (hr _ (rr j) ps).trans (hr _ (rr i) pi).symm
  rw [Board.tag,Board.tag,ye,sub_right_inj] at ex
  exact ⟨g i,g j,rr i,rr j,pi,ps,xi,ex.trans xi,
    B.separate (inj.ne ij) ((rr i).trans (rr j).symm) (by rw [rr,ee];exact ne)
      ((mono _ pi).trans (mono _ ps).symm) line⟩

#print axioms Board.same_bit
end Torus.BinaryThree
