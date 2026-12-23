import TorusFiveBinaryFlat

namespace Torus.BinaryThree
variable {n : ℕ}

def Transversal (n : ℕ) : Prop :=
  ∃ g : H n → Point, Cap (M n) (2^(n+n-1)) g ∧ (∀ x, ((g x).1:H n)=x) ∧
    ∀ x y, ∀ j<n+1, (2:ℤ)^j ∣ (g x).1-(g y).1 → (2:ℤ)^j ∣ 2*((g x).2-(g y).2)

theorem reduce_height (hn : 0<n) (B : Board n) : Transversal n := by
  obtain ⟨r,s,d,flat⟩ := B.flat hn
  obtain ⟨f,_,rr,c⟩ := B.slice r
  have pick (x : H n) := Shear.prescribed c s (x.val:ℤ)
  choose e ep ex using pick
  let F (x : H n) := B.f (f (e x))
  let g (x : H n) : Point := ((F x).1,(F x).2/4)
  have hor (x : H n) : ((g x).1:H n)=x := by
    have eq : (x.val:ℤ) ≡ (g x).1 [ZMOD (M n:ℕ)] :=
      by
        rw [Int.modEq_iff_dvd]
        change (↑(2^(n+1):ℕ):ℤ) ∣ (g x).1-(x.val:ℤ)
        rw [Nat.cast_pow]
        exact ex x
    simpa only [Int.cast_natCast,ZMod.natCast_zmod_val] using
      ((ZMod.intCast_eq_intCast_iff ..).mpr eq).symm
  have inv : Function.Injective e := by
    intro x y he
    rw [← hor x,← hor y]
    simp only [g,F,he]
  have equal (x y) : (F x).2 - (F y).2 = 4*((g x).2-(g y).2) := by
    have p : ((F x).2:Par)=((F y).2:Par) := (ep x).trans (ep y).symm
    have q : (↑((F x).2/2):Par)=↑((F y).2/2) :=
      (flat _ (rr _) (ep x)).trans (flat _ (rr _) (ep y)).symm
    rw [ZMod.intCast_eq_intCast_iff] at p q
    unfold Int.ModEq at p q
    norm_num at p q
    simp only [g]
    omega
  refine ⟨g,?_,hor,?_⟩
  · intro x y z xy xz yz line
    apply c (e x) (e y) (e z) (inv.ne xy) (inv.ne xz) (inv.ne yz)
    obtain ⟨a,b,t,u,ax,ay,bx,by'⟩ := line
    have move {v : H n} {l : ℤ} (he : (g v).2-(g x).2 ≡ l*u [ZMOD (2^(n+n-1):ℕ)]) :
        (F v).2-(F x).2 ≡ l*(4*u) [ZMOD (N n:ℕ)] := by
      have exp : (N n:ℤ)=4*(↑(2^(n+n-1):ℕ):ℤ) := by
        rw [N,show n+1+n=2+(n+n-1) by omega,pow_add,Nat.cast_mul]
        norm_num
      rw [equal,mul_left_comm,exp]
      exact he.mul_left' (c:=4)
    exact ⟨a,b,t,4*u,ax,move ay,bx,move by'⟩
  intro x y j hj h
  obtain ⟨k,dx,dy⟩ := Shear.match_row (a:=n+1) Nat.prime_two c (e x) (F y).1 hj h
  have py : B.par (f k)=s := Eq.trans (((ZMod.intCast_eq_intCast_iff _ _ 2).mpr
    (Int.modEq_iff_dvd.mpr ((dvd_pow_self _ (Nat.succ_ne_zero j)).trans dy))).symm) (ep x)
  obtain ⟨a,_,_,_,_,self,_⟩ := B.grid r
  have xx : B.X (f k)=B.X (f (e y)) := ((ZMod.intCast_eq_intCast_iff _ _ (M n)).mpr
    (Int.modEq_iff_dvd.mpr (by rw [M,Nat.cast_pow];exact dx))).symm
  have eq : f k=f (e y) := by
    have q := self _ (rr k)
    rw [xx,py] at q
    exact q.symm.trans (by simpa only [show B.par (f (e y))=s from ep y] using self _ (rr (e y)))
  rw [eq] at dy
  change (2:ℤ)^(j+1) ∣ (F y).2-(F x).2 at dy
  rw [equal,pow_succ',show (4:ℤ)*((g y).2-(g x).2)=2*(-(2*((g x).2-(g y).2))) by ring,
    Int.mul_dvd_mul_iff_left (by decide : (2:ℤ)≠0),dvd_neg] at dy
  exact dy

theorem obstruction (hn : 0<n) (full : HasCap (M n*3) (N n*9) (2*(M n*3))) :
    Transversal n := by
  obtain ⟨f,c⟩ := full
  exact reduce_height hn ⟨f,c⟩

#print axioms obstruction
end Torus.BinaryThree
