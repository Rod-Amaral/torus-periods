import TorusFiveArborOrbitRayBrookMatching
namespace Torus.Duplex.Ridge.Brook
open Rivulet
open Finset Dawn
open scoped Classical Pointwise
noncomputable section
variable {K m n h k d q:ℕ} [Fact q.Prime]
local notation "F" => ZMod q

variable {f g h:G q} {x y z a b c e:ZMod q} {p r s:Pt q}

variable {B T:Finset (G q)}


variable {w:Pt q→Pt q}

theorem standardized (L:Strong B K):
    ∃A:Finset (G q),Strong A K ∧ ∃v:Pt q→Pt q,respects A v ∧ v none=some 0:=by
  obtain ⟨w,W,J,H⟩:=L.matching
  obtain ⟨f,E,N⟩:=orient (W none).symm
  let v:=fun p=>act f (w (act f⁻¹ p))
  refine ⟨moved B f,L.recenter f,v,⟨?_,?_,?_⟩,?_⟩
  · intro p
    have :=(inj f).ne (W (act f⁻¹ p))
    rwa [cancel'] at this
  · intro p
    simp [v,J]
  · intro g I p
    rw [moved_pow] at I
    obtain ⟨h,U,rfl⟩:=mem_image.mp I
    unfold v
    rw [conj_act,H h U]
    change _=act f (w (act f⁻¹ (act f (act h (act f⁻¹ p)))))
    rw [cancel]
  unfold v
  have P:act f⁻¹ none=none:=by simpa using congrArg (act f⁻¹) E.symm
  rw [P,N]

structure Grid (B:Finset (G q)) (w:Pt q→Pt q) (c:F):Prop where
  respects:respects B w
  infinity:w none=some 0
  finite:w (some 1)=some c
  nonzero:c≠0
  distinct:c≠1

theorem grid (R:respects B w) (E:w none=some 0):
    ∃c:F,Grid B w c:=by
  have N:w (some 1)≠none:=fun h=>by
    have A:=R.2.1 (some 1)
    rw [h,E] at A
    exact zero_ne_one (Option.some.inj A)
  cases J:w (some 1) with
  | none=>contradiction
  | some c=>
    refine ⟨c,R,E,J,?_,?_⟩
    · intro Z
      have A:=R.2.1 (some 1)
      have V:=R.2.1 none
      rw [J,Z] at A
      rw [E,A] at V
      contradiction
    exact fun Z=>R.1 _ (by rw [J,Z])

def bunch (B:Finset (G q)):Finset (G q):=
  (stay B (some 1)).filter (fun g=>act g none≠none ∧ act g none≠some 0)

def imageX (g:G q):F:=(act g none).getD 0

theorem Grid.kept (Z:Grid B w c) (A:g∈stay B (some 1)):act g (some c)=some c:=by
  obtain ⟨L,R⟩:=mem_filter.mp A
  rw [←Z.finite,Z.respects.2.2 g L,R]

theorem Grid.trans (Z:Grid B w c) (I:f∈stay B (some 1)) (J:g∈stay B (some 1))
    (H:act f none=act g none):f=g:=by
  by_contra N
  have E:g⁻¹*f≠1:=fun e=>N (inv_mul_eq_one.mp e).symm
  have U:act (g⁻¹*f) (some 1)=some 1:=by
    rw [act_mul,(mem_filter.mp I).2,←(mem_filter.mp J).2,cancel,(mem_filter.mp J).2]
  have V:act (g⁻¹*f) (some c)=some c:=by
    rw [act_mul,Z.kept I,←Z.kept J,cancel,Z.kept J]
  have D:act (g⁻¹*f) none=none:=by rw [act_mul,H,cancel]
  exact Z.distinct (Option.some.inj (unique_other E D (by simp) (by simp) V U))

theorem Grid.enough (Z:Grid B w c):(stay B (some 1)).card≤(bunch B).card+2:=by
  let A:=stay B (some 1)\bunch B
  have C:A.card≤2:=by
    let V:Finset (Pt q):={none,some 0}
    have G:V.card≤2:=(card_insert_le _ _).trans (by simp)
    refine le_trans (card_le_card_of_injOn (fun g=>act g none) ?_ ?_) G
    · intro g I
      obtain ⟨L,R⟩:=mem_sdiff.mp I
      by_cases W:act g none=none
      · simp [V,W]
      have T:act g none=some 0:=by
        by_contra T
        exact R (mem_filter.mpr ⟨L,W,T⟩)
      simp [V,T]
    exact fun _ I _ J E=>Z.trans (mem_sdiff.mp I).1 (mem_sdiff.mp J).1 E
  have :=card_le_card_sdiff_add_card (s:=stay B (some 1)) (t:=bunch B)
  unfold A at C
  omega

end
end Torus.Duplex.Ridge.Brook
