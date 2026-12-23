import TorusFiveTwelveSlices
namespace Torus.Twelve
variable (B : Board)

def Board.on (i : I) (s : Par) (t b : H) : Prop :=
  B.par i = s ∧ B.Y i = t * B.X i + b

theorem Board.on_line {i j k : I} {s : Par} {t b : H}
    (hi : B.on i s t b) (hj : B.on j s t b) (hk : B.on k s t b) :
    Line 4 8 (B.f i) (B.f j) (B.f k) := by
  obtain ⟨a,ha⟩ := ZMod.intCast_surjective t
  have move (v) (hv : B.on v s t b) :
      (B.f v).2-(B.f i).2 ≡ ((B.f v).1-(B.f i).1)*(2*a) [ZMOD (8:ℕ)] := by
    have low : (B.f v).2 ≡ (B.f i).2 [ZMOD (2:ℕ)] :=
      (ZMod.intCast_eq_intCast_iff _ _ 2).mp (hv.1.trans hi.1.symm)
    have div : (B.f v).2-(B.f i).2 = 2*((B.f v).2/2-(B.f i).2/2) := by
      have d := Int.emod_add_mul_ediv (B.f v).2 2
      rw [show (B.f v).2%2 = (B.f i).2%2 from low] at d
      linear_combination Int.emod_add_mul_ediv (B.f i).2 2 - d
    have eq : (B.f v).2/2-(B.f i).2/2 ≡ ((B.f v).1-(B.f i).1)*a [ZMOD (4:ℕ)] := by
      rw [← ZMod.intCast_eq_intCast_iff,Int.cast_sub,Int.cast_mul,Int.cast_sub,ha]
      change B.Y v - B.Y i = (B.X v - B.X i)*t
      rw [hv.2,hi.2]
      ring
    rw [div,mul_left_comm]
    exact eq.mul_left' (c:=2)
  exact ⟨(B.f j).1-(B.f i).1,(B.f k).1-(B.f i).1,1,2*a,
    by simp,move j hj,by simp,move k hk⟩

theorem has_parity {f : Fin 8 → Point} (h : Cap 4 8 f) (s : Par) :
    ∃ i, ((f i).2 : Par) = s := by
  by_contra! ne
  have all (i j) : (f i).2 ≡ (f j).2 [ZMOD (2:ℕ)] := by
    rw [← ZMod.intCast_eq_intCast_iff]
    exact (by decide : ∀ a b t : Par, a ≠ t → b ≠ t → a = b) _ _ s (ne i) (ne j)
  let g (i) : Point := ((f i).1,(f i).2/2)
  have fsmall : HasCap 4 4 8 := by
    refine ⟨g,?_⟩
    intro i j k ij ik jk line
    apply h i j k ij ik jk
    obtain ⟨a,b,t,u,ax,ay,bx,by'⟩ := line
    have move {v : Fin 8} {c : ℤ} (he : (g v).2 - (g i).2 ≡ c*u [ZMOD (4:ℕ)]) :
        (f v).2-(f i).2 ≡ c*(2*u) [ZMOD (8:ℕ)] := by
      have eq : (f v).2-(f i).2 = 2*((f v).2/2-(f i).2/2) := by
        have d := Int.emod_add_mul_ediv (f v).2 2
        rw [show (f v).2%2 = (f i).2%2 from all v i] at d
        linear_combination Int.emod_add_mul_ediv (f i).2 2 - d
      rw [eq,mul_left_comm]
      exact he.mul_left' (c:=2)
    exact ⟨a,b,t,2*u,ax,move ay,bx,move by'⟩
  have full : tau 4 4 = 8 := le_antisymm (tau_bound _ _) (le_tau (by decide) fsmall)
  have bound := full_lower (a:=2) (b:=2) Nat.prime_two (by decide) full
  exact (by decide : ¬floorExp 2 2 ≤ 2) bound

def quad (x : H) : H := if x = 0 ∨ x = 1 then 0 else 2
def shape (t b x : H) : H := t*x+b+quad x

structure Graph (B : Board) (r : K) (s : Par) where
  idx : H → I
  row : ∀ x, B.r (idx x) = r
  par : ∀ x, B.par (idx x) = s
  hor : ∀ x, B.X (idx x) = x
  t : H
  b : H
  eq : ∀ x, B.Y (idx x) = shape t b x

theorem four_arithmetic : ∀ a b c d : H, c = a ∨ c = a+2 →
    d = b ∨ d = b+2 → c ≠ (b-a)*2+a → d ≠ (b-a)*3+a →
    c = shape (b-a) a 2 ∧ d = shape (b-a) a 3 := by decide +kernel

theorem graph_of_four (r : K) (s : Par) (g : H → I)
    (rr : ∀ x, B.r (g x)=r) (pr : ∀ x, B.par (g x)=s) (xx : ∀ x, B.X (g x)=x)
    (even : B.Y (g 2)=B.Y (g 0) ∨ B.Y (g 2)=B.Y (g 0)+2)
    (odd : B.Y (g 3)=B.Y (g 1) ∨ B.Y (g 3)=B.Y (g 1)+2) :
    Nonempty (Graph B r s) := by
  let a := B.Y (g 0)
  let t := B.Y (g 1)-a
  have inj : Function.Injective g := Function.LeftInverse.injective xx
  have left : B.on (g 0) s t a := ⟨pr _,by rw [xx,mul_zero,zero_add]⟩
  have right : B.on (g 1) s t a := ⟨pr _,by rw [xx,mul_one];exact (sub_add_cancel _ _).symm⟩
  have off (x) (x0 : 0 ≠ x) (x1 : 1 ≠ x) : B.Y (g x) ≠ t*x+a := by
    intro eq
    exact B.avoid (inj.ne (by decide : (0:H) ≠ 1)) (inj.ne x0) (inj.ne x1)
      (B.on_line left right ⟨pr x,by rw [xx,eq]⟩)
      (B.vertical3 ((rr 1).trans (rr 0).symm) ((rr x).trans (rr 0).symm))
  have p := four_arithmetic _ _ _ _ even odd (off 2 (by decide) (by decide)) (off 3 (by decide) (by decide))
  refine ⟨g,rr,pr,xx,t,a,fun x => ?_⟩
  rcases (by decide : ∀ x : H, x=0 ∨ x=1 ∨ x=2 ∨ x=3) x with rfl|rfl|rfl|rfl
  · simp [shape,quad,a]
  · simp [shape,quad,t]
  · exact p.1
  exact p.2

#print axioms graph_of_four
end Torus.Twelve
