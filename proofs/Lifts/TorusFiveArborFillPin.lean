import TorusFiveArborFillLaw
namespace Torus.Projection.Energy.Fill
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι κ:Type} {f:ι→Point} {V:Finset ι}
variable {t c x y:ℤ} {P Q:Point} {W:Finset Point}


def Joint (m:ℕ) (f:ι→Point) (V:Finset ι) :=
  ∀i∈V,∀j∈V,∀d:ℕ,d∣m → (f i).2≡(f j).2 [ZMOD d] → (f i).1≡(f j).1 [ZMOD d]

theorem Joint.restrict (A:Joint m f V) (J:n∣m) : Joint n f V :=
  fun i I j K d D=>A i I j K d (D.trans J)

theorem Joint.lower (A:Joint m f V) {S:Finset ι} (L:S⊆V) : Joint m f S :=
  fun _ I _ K=>A _ (L I) _ (L K)

theorem joint_pick {u:ℤ→ℤ} (L:Local m u) : Joint m f (pick m u f V):=by
  intro i I j J d D B
  have E:=Int.natCast_dvd_natCast.mpr D
  have M:(f i).1≡u (f i).2 [ZMOD m]:=(mem_filter.mp I).2
  have N:(f j).1≡u (f j).2 [ZMOD m]:=(mem_filter.mp J).2
  exact (M.of_dvd E).trans ((L _ D _ _ B).trans (N.of_dvd E).symm)

theorem Joint.choose (hp:p.Prime) (A:Joint (p^a) f V) :
    ∃u:ℤ→ℤ,Local (p^a) u ∧ pick (p^a) u f V=V:=by
  rcases V.eq_empty_or_nonempty with Z|⟨w,W⟩
  · exact ⟨fun _=>0,Rigid.constant _ _,by simp [pick,Z]⟩
  have M (x:ℤ):∃i∈V,∀j∈V,∀b≤a,(f j).2≡x [ZMOD ↑(p^b:ℕ)] → (f i).2≡x [ZMOD ↑(p^b:ℕ)]:=by
    let B:=fun h=> ∃j∈V,(f j).2≡x [ZMOD ↑(p^h:ℕ)]
    let l:=Nat.findGreatest B a
    obtain ⟨i,I,J⟩:=(Nat.findGreatest_spec (P:=B) (Nat.zero_le a)
      ⟨w,W,by simp [Int.modEq_iff_dvd]⟩:B l)
    refine ⟨i,I,?_⟩
    intro j K b L U
    have D:b≤l:=Nat.le_findGreatest (P:=B) L ⟨_,K,U⟩
    exact J.of_dvd (Int.natCast_dvd_natCast.mpr (pow_dvd_pow _ D))
  let R (x:ℤ) (i:ι) (b:ℕ):=(f i).2≡x [ZMOD ↑(p^b:ℕ)]
  let best (x:ℤ):=V.filter fun i=>∀j∈V,∀b≤a,R x j b → R x i b
  let select (S:Finset ι):=if U:S.Nonempty then U.choose else w
  let g (x:ℤ):=select (best x)
  have pickBest (x:ℤ) : g x∈best x:=by
    obtain ⟨i,I,J⟩:=M x
    have B:(best x).Nonempty:=⟨i,mem_filter.mpr ⟨I,J⟩⟩
    simp only [g,select,dite_eq_left B]
    exact B.choose_spec
  have G (x:ℤ):g x∈V:=(mem_filter.mp (pickBest x)).1
  have T (x:ℤ):=(mem_filter.mp (pickBest x)).2
  refine ⟨fun x=>(f (g x)).1,?_,?_⟩
  · intro d D x y Q
    obtain ⟨b,B,rfl⟩:=(Nat.dvd_prime_pow hp).mp D
    by_cases U:∃i∈V,R x i b
    · obtain ⟨i,I,J⟩:=U
      have X:R x (g x) b:=T x i I b B J
      have Y:R y (g y) b:=T y i I b B (Int.ModEq.trans J Q)
      exact A _ (G x) _ (G y) _ D ((Int.ModEq.trans X Q).trans (Int.ModEq.symm Y))
    have L (i) (I:i∈V) (j:ℕ) : R x i j ↔ R y i j:=by
      rcases le_total j b with K|K
      · have P:=Q.of_dvd (Int.natCast_dvd_natCast.mpr (pow_dvd_pow _ K))
        exact ⟨fun W=>Int.ModEq.trans W P,fun W=>Int.ModEq.trans W P.symm⟩
      have E:=Int.natCast_dvd_natCast.mpr (pow_dvd_pow p K)
      exact ⟨fun W=>False.elim (U ⟨i,I,Int.ModEq.of_dvd E W⟩),
        fun W=>False.elim (U ⟨i,I,(Int.ModEq.of_dvd E W).trans Q.symm⟩)⟩
    have K:best x=best y:=by
      apply filter_congr
      intro i I
      exact ⟨fun H j J z Z V=>(L i I z).mp (H j J z Z ((L j J z).mpr V)),
        fun H j J z Z V=>(L i I z).mpr (H j J z Z ((L j J z).mp V))⟩
    have E:g x=g y:=congrArg select K
    dsimp only
    rw [E]
  apply filter_true_of_mem
  intro i I
  exact A _ I _ (G _) _ (dvd_refl _) (Int.ModEq.symm (T _ _ I a le_rfl (.refl _)))

end Torus.Projection.Energy.Fill
