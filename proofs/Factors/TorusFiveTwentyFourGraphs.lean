import TorusFiveTwentyFourFlat
namespace Torus.TwentyFour

theorem has_parity {f : Fin 16 → Point} (h : Cap 8 32 f) (s : Par) :
    ∃ i, ((f i).2 : Par) = s := by
  by_contra! ne
  have all (i j) : (f i).2 ≡ (f j).2 [ZMOD (2:ℕ)] := by
    rw [← ZMod.intCast_eq_intCast_iff]
    exact (by decide : ∀ a b t : Par, a ≠ t → b ≠ t → a = b) _ _ s (ne i) (ne j)
  let g (i) : Point := ((f i).1,(f i).2/2)
  have fsmall : HasCap 8 16 16 := by
    refine ⟨g,?_⟩
    intro i j k ij ik jk line
    apply h i j k ij ik jk
    obtain ⟨a,b,t,u,ax,ay,bx,by'⟩ := line
    have move {v : Fin 16} {c : ℤ} (he : (g v).2 - (g i).2 ≡ c*u [ZMOD (16:ℕ)]) :
        (f v).2-(f i).2 ≡ c*(2*u) [ZMOD (32:ℕ)] := by
      have eq : (f v).2-(f i).2 = 2*((f v).2/2-(f i).2/2) := by
        have d := Int.emod_add_mul_ediv (f v).2 2
        rw [show (f v).2%2 = (f i).2%2 from all v i] at d
        linear_combination Int.emod_add_mul_ediv (f i).2 2 - d
      rw [eq,mul_left_comm]
      exact he.mul_left' (c:=2)
    exact ⟨a,b,t,2*u,ax,move ay,bx,move by'⟩
  have full : tau 8 16 = 16 := le_antisymm (tau_bound _ _) (le_tau (by decide) fsmall)
  have bound := full_lower (a:=3) (b:=4) Nat.prime_two (by decide) full
  exact (by decide : ¬floorExp 2 3 ≤ 4) bound

abbrev low : H →+* Par := ZMod.castHom (show 2 ∣ 8 by decide) Par

structure Graph (B : Board) (r : K) (s : Par) where
  idx : H → I
  row : ∀ x, B.r (idx x) = r
  par : ∀ x, B.par (idx x) = s
  hor : ∀ x, B.X (idx x) = x
  close : ∀ x y j, j < 3 → (2:ℤ)^j ∣ (B.f (idx y)).1-(B.f (idx x)).1 →
    (2:ℤ)^(j+1) ∣ (B.f (idx y)).2-(B.f (idx x)).2

theorem Board.graph (B : Board) (r : K) (s : Par) : Nonempty (Graph B r s) := by
  obtain ⟨f,_,rr,h⟩ := B.section8 r
  let p (i : Fin 16) := (B.X (f i),B.par (f i))
  have onto : Function.Surjective p := by
    rintro ⟨x,u⟩
    obtain ⟨v,hv⟩ := has_parity h u
    obtain ⟨w,rfl⟩ := ZMod.intCast_surjective x
    obtain ⟨i,dx,dy⟩ := Shear.match_row (a:=3) Nat.prime_two h v w (j:=0)
      (by decide) (by simp)
    exact ⟨i,Prod.ext ((ZMod.intCast_eq_intCast_iff _ _ 8).mpr
      (Int.modEq_iff_dvd.mpr dx)).symm (((ZMod.intCast_eq_intCast_iff _ _ 2).mpr
        (Int.modEq_iff_dvd.mpr dy)).symm.trans hv)⟩
  have inj := ((Fintype.bijective_iff_surjective_and_card p).mpr
    ⟨onto,by simp [H,Par,ZMod.card]⟩).1
  choose g eq using fun x => onto (x,s)
  have hor (x : H) : B.X (f (g x)) = x := congrArg Prod.fst (eq x)
  have pr (x : H) : B.par (f (g x)) = s := congrArg Prod.snd (eq x)
  refine ⟨fun x => f (g x),fun _ => rr _,pr,hor,?_⟩
  intro x y j hj e
  obtain ⟨i,hx,hy⟩ := Shear.match_row (a:=3) Nat.prime_two h (g x)
    (B.f (f (g y))).1 hj (by
      have hd : (2:ℤ)^j ∣ (B.f (f (g x))).1-(B.f (f (g y))).1 := by
        rw [← neg_sub];exact dvd_neg.mpr e
      norm_num
      exact hd)
  have xx : B.X (f i) = B.X (f (g y)) :=
    ((ZMod.intCast_eq_intCast_iff _ _ 8).mpr (Int.modEq_iff_dvd.mpr hx)).symm
  have yy : (2:ℤ) ∣ (B.f (f i)).2 - (B.f (f (g x))).2 :=
    (dvd_pow_self 2 (Nat.succ_ne_zero j)).trans hy
  have ps : B.par (f i) = s := ((ZMod.intCast_eq_intCast_iff _ _ 2).mpr
    (Int.modEq_iff_dvd.mpr yy)).symm.trans (pr x)
  have same : i = g y := inj (Prod.ext xx (ps.trans (pr y).symm))
  subst i
  exact hy

variable {B : Board} {r r' : K} {s : Par}
theorem Graph.inj (A : Graph B r s) : Function.Injective A.idx :=
  Function.LeftInverse.injective A.hor

theorem Graph.diff (A : Graph B r s) (D : Graph B r' s) (ne : r ≠ r') (x y : H) :
    A.idx x ≠ D.idx y :=
  fun e => ne ((A.row x).symm.trans ((congrArg B.r e).trans (D.row y)))


abbrev Graph.Y (A : Graph B r s) (x : H) := B.Y (A.idx x)
def Graph.W (A : Graph B r s) (x : H) : H := ↑((B.f (A.idx x)).2/4)

theorem Graph.same (A : Graph B r s) {x y : H} (e : low x = low y) :
    low (A.Y x) = low (A.Y y) := by
  have hx : (2:ℤ) ∣ (B.f (A.idx y)).1 - (B.f (A.idx x)).1 := by
    apply Int.modEq_iff_dvd.mp
    apply (ZMod.intCast_eq_intCast_iff _ _ 2).mp
    rw [← A.hor x,← A.hor y] at e
    simp only [Board.X,map_intCast] at e
    exact e
  have d : (4:ℤ) ∣ (B.f (A.idx y)).2 - (B.f (A.idx x)).2 := A.close x y 1 (by decide) hx
  simp only [Graph.Y,Board.Y,map_intCast, ZMod.intCast_eq_intCast_iff]
  change ((B.f (A.idx x)).2/2)%2 = ((B.f (A.idx y)).2/2)%2
  omega

theorem Graph.shared (A : Graph B r s) (x : H) : 4*A.W (x+4)=4*A.W x := by
  have h : ((2*(B.f (A.idx (x+4))).1:ℤ):H) = ↑(2*(B.f (A.idx x)).1) := by
    simp only [Int.cast_mul,Int.cast_ofNat]
    change 2*B.X (A.idx (x+4)) = 2*B.X (A.idx x)
    rw [A.hor,A.hor,mul_add,show (2:H)*4=0 by decide,add_zero]
  have hd := (ZMod.intCast_eq_intCast_iff ..).mp h
  have hx : (4:ℤ) ∣ (B.f (A.idx (x+4))).1 - (B.f (A.idx x)).1 := by
    rw [Int.modEq_iff_dvd] at hd
    norm_num at hd
    omega
  have d : (8:ℤ) ∣ (B.f (A.idx (x+4))).2 - (B.f (A.idx x)).2 := A.close x (x+4) 2 (by decide) hx
  have u : (4*((B.f (A.idx (x+4))).2/4))%8 = (4*((B.f (A.idx x)).2/4))%8 := by omega
  have w := (ZMod.intCast_eq_intCast_iff (4*((B.f (A.idx (x+4))).2/4))
    (4*((B.f (A.idx x)).2/4)) 8).mpr u
  simp only [Int.cast_mul,Int.cast_ofNat] at w
  exact w

#print axioms Board.graph
#print axioms Graph.shared
end Torus.TwentyFour
