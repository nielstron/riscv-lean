# fs_test/posix.ml ignores its -o option (the branch converts the trace but never writes it);
# posix_trace is posix.ml with that branch writing the trace with checkLib's trace_to_file.
s/| Some outfile -> fst (convert_trace tr Trace.TyTrace)/| Some outfile -> let (e, t) = convert_trace tr Trace.TyTrace in CheckLib.trace_to_file arch ~change_type:Trace.TyTrace t outfile; e/
