import "../foundations/outer_fragment"
import "../foundations/contraction"
import "uniform_selection"
import "boundary_tower"
import "boundary_rep"
import "fresh_boundary"
import "boundary_decoration"
import "parameter_factor"
import "direct_fresh_axes"
import "fresh_input_pair"

def DirectFreshParam (n : Dim) (G : Family)
  (I : (CompleteFamily G) .base → Type) (x : Cell ((boundary_n n G) .base))
  : Type
  ≔ ParameterAt n (CompleteFamily G) I (direct_interchange n G .base x)

def direct_pack_fresh_endpoints (n : Dim) (G : Family) (I : G .base → Type)
  (x : Cell ((boundary_n n G) .base)) (a : ParameterAt n G I (x .lo))
  (b : ParameterAt n G I (x .hi))
  : DirectFreshParam n G (FreshEndpoints G I) x
  ≔ match n [
| zero. ↦ (a, b)
| suc. k ↦
    let h ≔ direct_pack_fresh_endpoints k G I in
    let u ≔ interchange_base (boundary_n k G) x in
    (h (u .s0) (a .fst) (b .fst),
     (h (u .s1) (a .snd .fst) (b .snd .fst),
      rel h (u .s2) (a .snd .snd) (b .snd .snd)))]

def direct_fresh_param_boundary (n : Dim) (G H : Family)
  (I : (CompleteFamily G) .base → Type)
  (m : FamMap (DecoratedFamily (CompleteFamily G) I) H)
  (x : Cell ((boundary_n n G) .base)) (p : DirectFreshParam n G I x)
  : (boundary_n n H) .base
  ≔ dec_eval n (CompleteFamily G) H I m (direct_interchange n G .base x) p
