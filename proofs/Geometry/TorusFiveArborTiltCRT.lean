import TorusFiveArborTiltPartition
namespace Torus.Projection
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι:Type} {f:ι→Point} {V:Finset ι}

noncomputable def pick (d:ℕ) (u:ℤ→ℤ) (f:ι→Point) (V:Finset ι):Finset ι:=
  V.filter fun i=>(f i).1 ≡ u (f i).2 [ZMOD d]

def AffineTest (d k:ℕ) (f:ι→Point) (V:Finset ι):Prop:=
  ∀ t c:ℤ, (pick d (fun y=>t*y+c) f V).card=k

def Local (m:ℕ) (u:ℤ→ℤ):Prop:=
  ∀ d:ℕ, d∣m → ∀x y,x ≡ y [ZMOD d] → u x ≡ u y [ZMOD d]

theorem affine_iff : AffineTest d k f V ↔ Balanced d k f V:=by
  constructor
  · intro H t y c
    rw [←H t (c-t*y),pick,card_filter]
    apply sum_congr rfl
    intro i _
    have E:(f i).1-c ≡ t*((f i).2-y) [ZMOD d] ↔
        (f i).1 ≡ t*(f i).2+(c-t*y) [ZMOD d]:=by
      rw [Int.modEq_iff_dvd,Int.modEq_iff_dvd]
      ring_nf
    simp only [E]
  intro B t c
  rw [←B t 0 c,pick,card_filter]
  apply sum_congr rfl
  intro i _
  have E:(f i).1-c ≡ t*((f i).2-0) [ZMOD d] ↔
      (f i).1 ≡ t*(f i).2+c [ZMOD d]:=by
    rw [Int.modEq_iff_dvd,Int.modEq_iff_dvd]
    ring_nf
  simp only [E]

theorem pick_mul (co:m.Coprime n) {u v w:ℤ→ℤ}
    (l:∀y, w y ≡ u y [ZMOD m]) (r:∀y, w y ≡ v y [ZMOD n]):
    pick (m*n) w f V=pick n v f (pick m u f V):=by
  ext i
  simp only [pick,mem_filter,Nat.cast_mul,←Int.modEq_and_modEq_iff_modEq_mul
    (show (m:ℤ).natAbs.Coprime (n:ℤ).natAbs by simpa using co)]
  exact ⟨fun ⟨h,a,b⟩=>⟨⟨h,a.trans (l _)⟩,b.trans (r _)⟩,
    fun ⟨⟨h,a⟩,b⟩=>⟨h,a.trans (l _).symm,b.trans (r _).symm⟩⟩

theorem AffineTest.reduce (co:m.Coprime n) (H:AffineTest (m*n) k f V) (t c:ℤ):
    AffineTest n k f (pick m (fun y=>t*y+c) f V):=by
  intro l b
  obtain ⟨z,T,C,L,B⟩:=glue (r:=m) (s:=m) (u:=n) (v:=n)
    ((co.mul_right co).mul_left (co.mul_right co)) (t,c) (l,b)
  rw [←pick_mul (w:=fun y=>z.1*y+z.2) co (fun y=>(T.mul_right y).add C)
    (fun y=>(L.mul_right y).add B)]
  exact H z.1 z.2

#print axioms AffineTest.reduce

end Torus.Projection
