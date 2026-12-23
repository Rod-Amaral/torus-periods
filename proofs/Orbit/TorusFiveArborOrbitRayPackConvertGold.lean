import TorusFiveArborOrbitRayPackProof
namespace Torus.Duplex.Fill
open Digits Ovals Mix Finset
open scoped Classical
variable {q d:ℕ} [Fact q.Prime]
local notation "F" => ZMod q
variable {u v w:ZMod q}

def hueIndex (x:Triad.C) (b:Bool):Shade 2:=if b then 3 else if x=0 then 0 else if x=1 then 2 else 1

theorem distinct_paint:∀a b:Triad.C,a≠3 → b≠3 → a≠b → ∀x y:Bool,
    (x=true → a=2) → (y=true → b=2) → ¬Sync (hueIndex a x) (hueIndex b y) 0:=by
  decide +kernel

theorem good_paint:∀b:Triad.C,b≠3 → b≠2 → ¬Sync 0 (3:Shade 2) (hueIndex b false):=by
  decide +kernel

variable (S:Triad.Scheme q) (m:ZMod q) (P:S.colour m=2)

def shadeAt (S:Triad.Scheme q) (m u:F):Shade 2:=hueIndex (S.colour u) (decide (u=m))

theorem shade_m:shadeAt S m m=3:=by simp [shadeAt,hueIndex]

include P
theorem not_hot:m∉S.hot:=by
  intro H
  have E:=(S.one m H).symm.trans P
  exact (by decide:(1:Triad.C)≠2) E

theorem shade_on (U:u∈S.hot):shadeAt S m u=2:=by
  have D:u≠m:=fun h=>not_hot S m P (h ▸ U)
  simp [shadeAt,hueIndex,D,S.one _ U]

theorem mid_shade (U:u∈S.hot) (D:m≠w)
    (H:(w-m)*(S.tip u-m^2)=(w^2-m^2)*(u-m)):
    ¬Sync 0 (shadeAt S m m) (shadeAt S m w):=by
  have R:=S.chord _ U m w D H
  rw [P] at R
  rw [shade_m,shadeAt,decide_eq_false (Ne.symm D)]
  exact good_paint _ (S.valid _) R.symm

omit P in
def lift (S:Triad.Scheme q) (m:F) (P:S.colour m=2):Plan q 2 where
  odd:=S.odd
  pos:=by decide
  H:=S.hot
  M:={m}
  sep:=by simpa using not_hot S m P
  tip:=S.tip
  bar:=2
  line:=shadeAt S m
  nz:=by decide
  one:=fun _ U=>shade_on S m P U
  spare:=by
    intro v h
    obtain rfl:=mem_singleton.mp h
    rw [shade_m]
    decide +kernel
  uniq:=by
    intro v h w E
    obtain rfl:=mem_singleton.mp h
    rw [shade_m] at E
    by_contra D
    rw [shadeAt,decide_eq_false (Ne.symm D)] at E
    exact (by decide +kernel:∀a:Triad.C,(3:Shade 2)≠hueIndex a false) _ E
  avoid:=S.avoid
  cap:=S.cap
  chord:=by
    intro u U v w D H
    exact distinct_paint _ _ (S.valid _) (S.valid _) (S.chord _ U v w D H) (decide (v=m)) (decide (w=m))
      (by simp;intro h;rw [h,P]) (by simp;intro h;rw [h,P])
  mid:=by
    intro u U v h w D H
    obtain rfl:=mem_singleton.mp h
    exact ⟨by simpa using D.symm,mid_shade S _ P U D H⟩

end Torus.Duplex.Fill
